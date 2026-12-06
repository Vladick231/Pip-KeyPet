# Зміни в `firmware/main/ble.c`: Android + Windows + macOS

Не компілював і не тестував. Вставляйте по порядку.

## 0. Що змінюється

1. Android, Windows і macOS отримують те саме HID-підключення, що й комп'ютер (миша, PageUp/PageDown, медіаклавіші). Це вже було, лише виправляємо випадок, коли Android назвався «телефоном».
2. Новий власний GATT-сервіс **Pip Link** для сповіщень, музики та часу з Android-застосунку або з комп'ютерної програми. Запис захищений (потрібне сполучення з порівнянням чисел), тому сторонній пристрій не зможе підсунути чужі сповіщення.
3. Команди назад (закрити, прийняти, відхилити, пауза, далі, гучність) ідуть через notify.

## 1. Передоголошення (поруч із `static uint16_t pair_conn ...`)

```c
static void link_cmd(uint8_t c, uint32_t uid);
static int lnk_access(uint16_t conn, uint16_t attr, struct ble_gatt_access_ctxt *ctxt, void *arg);
static ble_uuid128_t LNK, LNK_RX, LNK_TX;
static uint16_t lnk_tx, link_conn = BLE_HS_CONN_HANDLE_NONE; /* the companion app's link (Android, a computer) */
```

## 2. `command()`: команди йдуть у Pip Link, якщо немає ANCS/AMS

Замініть ці рядки:

```c
    case PHONE_NOTE_DISMISS: if (b.cp) ancs_action(uid, 1); else link_cmd('D', uid); break;
    case PHONE_CALL_ANSWER: if (b.cp) ancs_action(uid, 0); else link_cmd('A', uid); break;
    case PHONE_CALL_DECLINE: if (b.cp) ancs_action(uid, 1); else link_cmd('X', uid); break;
```

і блок з `b.rc`:

```c
        if (b.rc) ble_gattc_write_flat(b.conn, b.rc, &remote[cmd], 1, NULL, NULL);
        else {
            static const char lc[] = {[PHONE_PLAY_PAUSE] = 'P', [PHONE_NEXT] = 'n', [PHONE_PREV] = 'p', [PHONE_VOL_UP] = '+', [PHONE_VOL_DOWN] = '-'};
            link_cmd((uint8_t)lc[cmd], 0);
        }
        break;
```

## 3. `step()`, case 16: Android не повинен лишатися «телефоном без сервісів»

Було:

```c
            if (!b.ns && !b.eu && !b.is_phone) {
```

Стало (після 3 марних спроб будь-хто без ANCS/AMS стає «комп'ютером» з HID, навіть якщо назвався телефоном):

```c
            if (!b.ns && !b.eu && (!b.is_phone || b.retries > 3)) {
```

## 4. `gap_event`, `BLE_GAP_EVENT_DISCONNECT`: на самому початку case

```c
        if (e->disconnect.conn.conn_handle == link_conn) {
            link_conn = BLE_HS_CONN_HANDLE_NONE;
            if (!b.ready) ui(ui_link_off, NULL);
        }
```

(без `break`, далі працює стара логіка)

## 5. Код Pip Link (вставити перед `static const struct ble_gatt_svc_def services[]`)

Протокол: перший байт це тип, далі поля. Рядки UTF-8, закінчуються нулем. Числа little-endian.

| Тип | Напрямок | Вміст |
|---|---|---|
| `N` | телефон → Pip | uid(4) quiet(1) година(1) хвилина(1) застосунок\0 заголовок\0 текст\0 |
| `G` | телефон → Pip | uid(4): сповіщення зникло |
| `C` | телефон → Pip | uid(4) ім'я\0: вхідний дзвінок |
| `E` | телефон → Pip | uid(4): дзвінок закінчився |
| `T` | телефон → Pip | грає(1) тривалість_с(2) позиція_с(2) назва\0 виконавець\0 |
| `V` | телефон → Pip | гучність 0..100 (1 байт) |
| `S` | телефон → Pip | epoch UTC(4) зсув_хв(2, зі знаком) |
| `D` `A` `X` | Pip → телефон | uid(4): закрити, прийняти, відхилити |
| `P` `n` `p` `+` `-` | Pip → телефон | uid(4) (нулі): пауза, далі, назад, гучніше, тихіше |

Текст сповіщення краще обрізати в застосунку до ~200 байтів, щоб він вмістився в один запис.

```c
/* ---------- Pip Link: a companion app (Android, a computer) sends notifications, music and the time ---------- */
typedef struct { uint32_t uid; bool quiet; int h, m; char app[48], title[66], text[482]; } lnote_t;

static void ui_lnk_note(void *a)
{
    lnote_t *n = a;
    phone_note(n->uid, n->app, n->title[0] ? n->title : n->app, n->text, n->h, n->m, n->quiet);
}
static void ui_lnk_call(void *a)
{
    lnote_t *n = a;
    b.call_uid = n->uid;
    phone_call(n->uid, n->title[0] ? n->title : "Звонок", "входящий");
}

static void take(const uint8_t **p, const uint8_t *end, char *dst, size_t cap) /* the next zero-ended string */
{
    const uint8_t *s = *p;
    while (*p < end && **p) (*p)++;
    size_t n = (size_t)(*p - s);
    if (n >= cap) n = cap - 1;
    memcpy(dst, s, n);
    dst[n] = 0;
    trim_utf8(dst);
    if (*p < end) (*p)++;
}

static int lnk_access(uint16_t conn, uint16_t attr, struct ble_gatt_access_ctxt *ctxt, void *arg)
{
    if (ctxt->op != BLE_GATT_ACCESS_OP_WRITE_CHR) return 0;
    uint8_t d[600];
    uint16_t n = 0;
    if (ble_hs_mbuf_to_flat(ctxt->om, d, sizeof d, &n) || n < 1) return 0;
    if (conn == pending) ble_npl_callout_stop(&claim), pending = BLE_HS_CONN_HANDLE_NONE; /* not the debug page, not the iPhone */
    if (link_conn != conn) {
        link_conn = conn;
        ESP_LOGI(TAG, "companion app connected");
        if (!b.ready) ui(ui_link_on, NULL);
    }
    const uint8_t *p = d + 1, *end = d + n;
    static lnote_t ln;
    switch (d[0]) {
    case 'N': /* uid, quiet, hour, minute, app, title, text */
        if (n < 8 || phone_privacy() == PHONE_PRIV_OFF) break;
        memset(&ln, 0, sizeof ln);
        memcpy(&ln.uid, p, 4);
        ln.quiet = p[4], ln.h = p[5], ln.m = p[6];
        p += 7;
        take(&p, end, ln.app, sizeof ln.app);
        take(&p, end, ln.title, sizeof ln.title);
        take(&p, end, ln.text, sizeof ln.text);
        ui(ui_lnk_note, &ln);
        break;
    case 'G':
    case 'E': {
        uint32_t uid;
        if (n < 5) break;
        memcpy(&uid, p, 4);
        ui(ui_gone, &uid);
        break;
    }
    case 'C':
        if (n < 5) break;
        memset(&ln, 0, sizeof ln);
        memcpy(&ln.uid, p, 4);
        p += 4;
        take(&p, end, ln.title, sizeof ln.title);
        ui(ui_lnk_call, &ln);
        break;
    case 'T': /* playing, duration, position, title, artist */
        if (n < 6) break;
        np.playing = p[0], np.dur = p[1] | p[2] << 8, np.pos = p[3] | p[4] << 8;
        p += 5;
        take(&p, end, np.title, sizeof np.title);
        take(&p, end, np.artist, sizeof np.artist);
        ui(ui_track, NULL);
        break;
    case 'V':
        if (n < 2) break;
        np.vol = (p[0] > 100 ? 100 : p[0]) / 100.0f;
        ui(ui_volume, NULL);
        break;
    case 'S': { /* epoch UTC, zone in minutes */
        if (n < 7) break;
        uint32_t t;
        int16_t zone;
        memcpy(&t, p, 4);
        memcpy(&zone, p + 4, 2);
        struct timeval tv = {.tv_sec = t};
        settimeofday(&tv, NULL);
        tz_min = zone;
        ESP_LOGI(TAG, "time from the companion app: UTC%+d min", zone);
        break;
    }
    }
    return 0;
}

static void link_cmd(uint8_t c, uint32_t uid) /* to the companion app */
{
    if (link_conn == BLE_HS_CONN_HANDLE_NONE || !lnk_tx) return;
    uint8_t m[5] = {c};
    memcpy(&m[1], &uid, 4);
    ble_gatts_notify_custom(link_conn, lnk_tx, ble_hs_mbuf_from_flat(m, sizeof m));
}
```

## 6. Таблиця сервісів: додати **останнім**, перед завершальним `{0},`

(останнім, щоб кешовані handles на iPhone не зсунулися)

```c
    {.type = BLE_GATT_SVC_TYPE_PRIMARY, .uuid = &LNK.u,
     .characteristics = (struct ble_gatt_chr_def[]){
         {.uuid = &LNK_RX.u, .access_cb = lnk_access,
          .flags = BLE_GATT_CHR_F_WRITE | BLE_GATT_CHR_F_WRITE_NO_RSP | BLE_GATT_CHR_F_WRITE_AUTHEN},
         {.uuid = &LNK_TX.u, .access_cb = lnk_access, .val_handle = &lnk_tx, .flags = BLE_GATT_CHR_F_NOTIFY}, {0}}},
```

`WRITE_AUTHEN` означає, що записувати можна лише після сполучення з порівнянням чисел.

## 7. `ble_start()`: UUID (поруч з `uuid(&DBG_TX, ...)`)

```c
    uuid(&LNK, "5049504C-494E-4B45-5950-455400000001");
    uuid(&LNK_RX, "5049504C-494E-4B45-5950-455400000002");
    uuid(&LNK_TX, "5049504C-494E-4B45-5950-455400000003");
```

## 8. Новий макет сервісів

```c
#define GATT_LAYOUT 3 /* 3: Pip Link service */
```

## 9. Напрямок прокрутки

`WHEEL_SIGN` зараз `1` (macOS з natural scrolling). Для Windows і Android потрібно `-1`. Прошивка не знає, хто підключився. Тому пропоную зробити його змінною `wheel_sign` і виставляти за типом хоста або з налаштувань (потрібні `phone.c` / налаштування UI).
