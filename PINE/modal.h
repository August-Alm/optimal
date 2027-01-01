enum { MODAL_CELLS = 1 << 20, MODAL_WATCHES = 1 << 14, MODAL_STRIDE = 48 };
typedef struct { port kind, fields[2]; } modal_cell;
typedef struct { u64 node, ticket; pair link; port left, right; } modal_producer;
typedef struct { u64 node, ticket; } modal_wait;
typedef struct { unsigned fuel; u64 blocker; port request; } modal_scan;
static struct {
    unsigned char *arena;
    u64 used, floor, generation, depth, advances, conversions, deferred, snapshots;
    modal_producer producers[MODAL_WATCHES];
    modal_wait waits[MODAL_WATCHES];
} modal_state;

_Static_assert(sizeof(buf) + sizeof(modal_cell) <= MODAL_STRIDE, "modal cell size");

static void modal_start(const char *mode) {
    modal_advance = mode && !strcmp(mode, "advance");
    if (!modal_advance && !(mode && !strcmp(mode, "snapshot"))) return;
    modal_state.arena = aligned_alloc(16, MODAL_CELLS * MODAL_STRIDE);
    if (!modal_state.arena) modal_advance = 0;
    else modal_admission = 1;
}

static void modal_reset(void) {
    if (!modal_state.arena) return;
    free(modal_state.arena);
    memset(&modal_state, 0, sizeof modal_state);
    modal_advance = 0;
}

static inline int modal_handle(port value) {
    return RAW(value) == BUF && modal_state.arena &&
        value - (uintptr_t)modal_state.arena < MODAL_CELLS * MODAL_STRIDE;
}

static port modal_open(port value, int shared) {
    modal_cell cell;
    memcpy(&cell, BUFP(value)->d, sizeof cell);
    u64 slot = allocate_node(shared);
    local.mem[slot] = cell.fields[0];
    local.mem[slot + 1] = cell.fields[1];
    return cell.kind | slot << 16;
}

static port modal_read(port value, modal_scan *scan, unsigned depth, int save) {
    port request = 0;
    while (RAW(value) == VAR) {
        u64 node = value >> 17;
        if (!node || !scan->fuel) return 0;
        scan->fuel--;
        pair link = local.links[node];
        if (link.a >> 17 != node) return 0;
        if (RAW(link.a) != DUP) {
            scan->blocker = node;
            scan->request = request ? request : link.a;
            return 0;
        }
        if (!request) request = link.a;
        value = link.b;
    }
    if (value == ERA || RAW(value) == NUM || modal_handle(value)) return value;
    if (!depth || !scan->fuel || RAW(value) != PAIR || !(value >> 17)) return 0;
    pair link = local.links[value >> 17];
    if (link.a != value || KIND(link.b) == PACKED_APP) return 0;
    scan->fuel--;
    modal_cell cell = {.kind = KIND(value)};
    for (unsigned side = 0; side < 2; side++) {
        cell.fields[side] = modal_read(local.mem[(value >> 16) + side], scan, depth - 1, save);
        if (!cell.fields[side]) return 0;
    }
    if (!save) return value;
    if (modal_state.used == MODAL_CELLS) return 0;
    buf *handle = (buf *)(modal_state.arena + MODAL_STRIDE * modal_state.used++);
    atomic_init(&handle->rc, UINT64_MAX);
    handle->len = 0;
    memcpy(handle->d, &cell, sizeof cell);
    return (port)handle | BUF;
}

static int modal_ready(port value) {
    modal_scan scan = {.fuel = 32768};
    return modal_state.arena && RAW(value) == PAIR && MODAL_CELLS - modal_state.used > 65537 &&
        modal_read(value, &scan, 512, 0) != 0;
}

static void modal_prepare(const u64 *nodes, u64 count) {
    if (modal_state.generation) {
        memset(modal_state.producers, 0, sizeof modal_state.producers);
        memset(modal_state.waits, 0, sizeof modal_state.waits);
        modal_state.generation = 0;
    }
    for (u64 index = 0; index < count; index++) {
        pair link = local.links[nodes[index]];
        if (RAW(link.b) != PAIR) continue;
        u64 mark = modal_state.used;
        modal_scan scan = {.fuel = 32768};
        port handle = modal_read(link.b, &scan, 512, 1);
        if (!handle) { modal_state.used = mark; continue; }
        wire(ERA, link.b);
        wire(link.a, handle);
        modal_state.snapshots++;
    }
    u64 floor = 8 * modal_state.used;
    if (floor > MODAL_CELLS) floor = MODAL_CELLS;
    modal_state.floor = floor < pine_cap / 4 ? floor : pine_cap / 4;
}

static void modal_forget(u64 node) {
    if (local.lane || local.worker_id) return;
    unsigned index = node % MODAL_WATCHES;
    if (modal_state.producers[index].node == node) modal_state.producers[index].node = 0;
    if (modal_state.waits[index].node == node) modal_state.waits[index].node = 0;
}

static int modal_unchanged(const modal_producer *entry, u64 node) {
    return node && entry->node == node && entry->link.a == local.links[node].a &&
        entry->link.b == local.links[node].b && entry->left == local.mem[2 * node] &&
        entry->right == local.mem[2 * node + 1];
}

static void modal_inherit(u64 ticket, u64 slot) {
    u64 node = slot / 2;
    modal_state.waits[node % MODAL_WATCHES] = (modal_wait){node, ticket};
}

static int modal_retry(port fan, port *value, u64 *ticket) {
    if (local.depth < modal_state.depth) modal_state.depth = 0;
    if (modal_state.used == MODAL_CELLS) return 0;
    u64 node = *value >> 17;
    modal_wait wait = modal_state.waits[node % MODAL_WATCHES];
    modal_producer *entry = &modal_state.producers[wait.ticket % MODAL_WATCHES];
    if (wait.node == node && wait.ticket && wait.ticket == entry->ticket && modal_unchanged(entry, entry->node)) {
        *ticket = wait.ticket;
        modal_state.deferred++;
        return 0;
    }
    u64 mark = modal_state.used;
    modal_scan scan = {.fuel = 65536};
    port handle = modal_read(*value, &scan, 512, 1);
    if (handle) {
        wire(ERA, *value);
        *value = handle;
        modal_state.conversions++;
        return 0;
    }
    modal_state.used = mark;
    node = scan.blocker;
    if (!node) return 0;
    unsigned index = node % MODAL_WATCHES;
    entry = &modal_state.producers[index];
    if (!modal_unchanged(entry, node)) {
        u64 id = ++modal_state.generation * MODAL_WATCHES + index;
        *entry = (modal_producer){node, id, local.links[node], local.mem[2 * node], local.mem[2 * node + 1]};
    }
    *ticket = entry->ticket;
    port agent = entry->link.a;
    if (modal_state.depth || modal_state.advances >= 65536 || local.depth + 2 >= pine_cap / 2 ||
        !(RAW(agent) == APP || (RAW(agent) == OPR && KIND(agent) >> 4 < SWI))) return 0;
    local.waiting[local.depth++] = fan;
    modal_state.depth = local.depth;
    local.waiting[local.depth++] = scan.request;
    modal_state.advances++;
    return 1;
}