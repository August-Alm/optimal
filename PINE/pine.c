#include "pine_ops.h"
#include <fcntl.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef struct { port a, b; } pair;

#define KIND(p)  ((p) & 0xFFFF)
#define ISVAL(p) (RAW(p) - NUM < 3)     // NUM, BUF or TOK

u64 pine_cap = 1ull << 28, pine_itrs;
static port **defs, arg[16];
static int program_argc;
static char **program_argv;
static port **entries;
struct reduction {
    port (*mapper)(port, port);
    unsigned combine;
    enum { INVARIANT, INDEXED, INDEXED_PAIR } mode;
    port limit, prefix;
};
static struct loop {
    port limit, delta, chain;
    u64 work;
    port body[];
} **loops;
static buf **literals;
static u64 literal_count;
static u64 na, max_nodes;
enum { CUT_LIMIT = 128, MAX_WORKERS = 32, FUTURE = 7 };
struct region;
struct reducer {
    struct region *region;
    port *mem, *waiting;
    pair *links;
    u64 *loc, *identity, *expansions;
    port *template_nodes;
    u64 top, fl, allocated, threshold, collections, reclaimed, interactions;
    u64 direct_calls, skipped_binders, tail_reuses, packed_calls;
    int round_full;
    u64 depth, labels, epoch;
    u64 credit, tail;
    int lane;
    port recent[16];
    unsigned children, await_child, await_fan;
    u64 claim;
    u64 *deferred, capacity, first, last, bypasses;
    unsigned budget, pending, worker_id;
    unsigned attempts[SWI];
    u64 retry_epoch[SWI];
    u64 sample_slot, sample_epoch, stream_code, nested_epoch;
    port sample_left, sample_right;
    unsigned stream_base, stream_width, stream_right, nested_stream;
    port split_branch;
#ifdef PINE_TRANSITIONS
    struct { u64 slots[3]; unsigned tags[3], pending, fields; } observation;
#endif
    struct task *outstanding[MAX_WORKERS];
    struct task *blocked;
    int remote;
    u64 instances[4096], crossings[4096][3], class_id[4096], class_epoch[4096];
};
static _Thread_local struct reducer primary, *current;
#define local (*current)

#ifdef PINE_TRANSITIONS
enum { CASE_SITES = 65536 };
static _Atomic u64 case_sites[CASE_SITES];
static port *observed_heap;
static u64 projections[5], producer_vetoes;
static int modal_gated;

static inline void forget_guard(u64 slot) {
    if (observed_heap == local.mem)
        atomic_store_explicit(&case_sites[(slot >> 1) % CASE_SITES], 0, memory_order_relaxed);
    if (!local.observation.pending) return;
    for (unsigned pos = 0; pos < 3; pos++)
        if ((local.observation.pending & (1u << pos)) && local.observation.slots[pos] == slot)
            local.observation.pending = 0;
}
#endif

static void die(const char *s) { fprintf(stderr, "pine: %s\n", s); exit(1); }

static inline u64 allocate_node(int reserved) {
    local.allocated++;
    if (local.fl) {
        u64 n = local.fl;
        local.fl = local.mem[n];
    #ifdef PINE_TRANSITIONS
        forget_guard(n);
    #endif
        if (reserved) local.credit--;
        return n;
    }
    if (reserved) die("shared allocation exceeded reservation");
    if (local.top == pine_cap) die("out of memory");
#ifdef PINE_TRANSITIONS
    forget_guard(local.top);
#endif
    return (local.top += 2) - 2;
}

static inline u64 mk(void) { return allocate_node(local.lane); }

static int modal_advance;
static void modal_forget(u64 node);

static inline void release_node(u64 n, int reserved) {
    if (modal_advance) modal_forget(n / 2);
    if (reserved) {
        if (!local.fl) local.tail = n;
        local.credit++;
    }
    local.allocated--;
    local.mem[n] = local.fl;
    local.fl = n;
}

static inline void rm(u64 n) { release_node(n, local.lane); }

static __attribute__((noinline)) void offer(port agent);
static int join_operand(u64 slot);
static int shared_mode;
static int choosing_pool;
static int async_fans;
static int modal_admission;
static _Atomic int collect_requested;
static void shared_offer(port agent);
static int pipeline(u64 root, u64 work);
static int linear_enabled;
static int piping;
static int lane_offer(port agent, port left);
static int lane_join(unsigned index);
static int frozen(u64 node);
static int demand_fan(port edge, int key);
static int expose_fan(port agent, port value);
#include "scheduler.h"

static unsigned char *impure;
enum { PACKED_APP = APP | (4095 << 4) };
static int packed_entries;

static inline port packed_ref(pair link) {
    return KIND(link.a) == PACKED_APP && packed_entries ? PINE_REF(KIND(link.b) >> 4) : 0;
}

typedef struct {
    port callee;
    u64 slots[3];
    unsigned count;
} call_view;

static inline call_view inspect_app(pair link) {
    port ref = packed_ref(link);
    u64 last = link.a >> 16, first = link.b >> 16;
    if (!ref) return (call_view){link.b, {last}, 1};
    switch (entries[ref >> 4][0]) {
    case 2: return (call_view){ref, {last}, 1};
    case 3: return (call_view){ref, {first, last}, 2};
    default: return (call_view){ref, {first, first + 1, last}, 3};
    }
}

typedef struct {
    u64 source[CUT_LIMIT], count;
    u64 copy_left;
    port first_ref, remote;
    int reached;
} cut;

static int include_peer(cut *part, port peer, port boundary) {
    if (TAG(peer) == FUTURE) return 0;
    if (part->remote && peer == part->remote) {
        part->reached = 1;
        return 1;
    }
    if (TAG(peer) == REF) {
        if (!part->first_ref) part->first_ref = peer;
        return !impure[peer >> 4];
    }
    if (TAG(peer) != VAR && TAG(peer) < CON) return TAG(peer) != TOK;
    u64 node = peer >> 17;
    if (node == boundary >> 17) return peer == boundary;
    if (local.lane && frozen(node)) return 0;
    if (!node || !local.links[node].a) return 0;
    port ref = packed_ref(local.links[node]);
    if (ref && !include_peer(part, ref, boundary)) return 0;
    if (TAG(local.links[node].a) == OPR) {
        u64 code = (KIND(local.links[node].a) >> 4) & 0x7ff;
        if (code == PUSH || code == CALL) return 0;
    }
    for (u64 index = 0; index < part->count; index++)
        if (part->source[index] == node) return 1;
    if (part->count == CUT_LIMIT) return 0;
    part->source[part->count++] = node;
    return 1;
}

static int isolate_until(cut *part, port start, port boundary, port remote) {
    part->remote = remote;
    part->reached = 0;
    part->count = 0;
    part->first_ref = 0;
    if (!include_peer(part, start, boundary)) return 0;
    for (u64 index = 0; index < part->count; index++) {
        u64 node = part->source[index];
        if (!include_peer(part, local.links[node].b, boundary) ||
            !include_peer(part, local.mem[2 * node], boundary) ||
            !include_peer(part, local.mem[2 * node + 1], boundary)) return 0;
    }
    return part->count != 0;
}

static int isolate(cut *part, port start, port boundary) {
    return isolate_until(part, start, boundary, 0);
}


port pine_pair(port first, port second) {
    u64 node = mk();
    local.links[node / 2].a = 0;
    local.mem[node] = first;
    local.mem[node + 1] = second;
    record(first, node << 16);
    record(second, (node + 1) << 16);
    return PAIR | node << 16;
}

static inline void mark(port value, unsigned char *seen, u64 *stack, u64 *size) {
    if (TAG(value) != VAR && TAG(value) < CON) return;
    u64 index = value >> 17;
    if (index && !seen[index]) {
        seen[index] = 1;
        stack[(*size)++] = index;
    }
}

static void schedule_collection(void) {
    local.threshold = 2 * local.allocated + 16384;
    u64 heap_nodes = local.top / 2;
    if (local.threshold < heap_nodes / 4) local.threshold = heap_nodes / 4;
    if (local.threshold >= pine_cap / 2) local.threshold = (local.allocated + pine_cap / 2) / 2;
}

static void shared_roots(unsigned char *seen, u64 *stack, u64 *size);

static void trace(unsigned char *seen) {
    u64 *stack = malloc(local.top / 2 * sizeof *stack), size = 0;
    if (!stack) die("collector allocation failed");
    mark(local.mem[0], seen, stack, &size);
    if (shared_mode) shared_roots(seen, stack, &size);
    for (u64 index = 0; index < local.depth; index++) mark(local.waiting[index], seen, stack, &size);
    while (size) {
        u64 index = stack[--size];
        mark(local.mem[2 * index], seen, stack, &size);
        mark(local.mem[2 * index + 1], seen, stack, &size);
        if (local.links[index].a) mark(local.links[index].b, seen, stack, &size);
    }
    free(stack);
}

static void pipeline_sweep(const unsigned char *seen);

static inline void dispose_node(u64 index) {
    drop(local.mem[2 * index]);
    drop(local.mem[2 * index + 1]);
    if (local.links[index].a) drop(local.links[index].b);
}

static void sweep(int keep_roots) {
    unsigned char *seen = calloc(local.top / 2, 1);
    if (!seen) die("collector allocation failed");
    for (u64 slot = local.fl; slot; slot = local.mem[slot]) seen[slot / 2] = 1;
    if (keep_roots) trace(seen);
    u64 before = local.allocated;
    if (piping && local.top / 2 >= 32768) pipeline_sweep(seen);
    else {
        for (u64 index = local.top / 2 - 1; index; index--) {
            if (seen[index]) continue;
            dispose_node(index);
            rm(2 * index);
        }
    }
    free(seen);
    local.collections++;
    local.reclaimed += before - local.allocated;
    schedule_collection();
}

static inline void wire(port a, port b) {
    if (!TAG(a)) local.mem[a >> 16] = b;
    if (!TAG(b)) local.mem[b >> 16] = a;
    push(a, b);
}

#include "modal.h"

static inline double flt(port p) { double d; p &= ~15ull; memcpy(&d, &p, 8); return d; }
static inline port fnum(double d) {
    port p;
    memcpy(&p, &d, 8);
    return (p & ~15ull) | NUM;
}

static inline port float_to_int(port number) {
    double value = flt(number);
    return NUMP(value >= -0x1p59 && value < 0x1p59 ? (i64)value : 0);
}

#ifdef PINE_EXTENSIONS
#include PINE_EXTENSIONS
#ifdef PINE_SCANS
static port invalid_scan(port left, port right) {
    (void)left; (void)right;
    die("scan without argument frame");
    return ERA;
}
#endif
#define BUILTIN(name, code, left, right, result) _Static_assert(name == code, "wrong builtin code");
#define CUSTOM(name, code, left, right, result, fn) \
    _Static_assert(code >= 64 && code < FLIP, "invalid custom opcode"); enum { name = code };
#include PINE_OPERATOR_LIST
#undef BUILTIN
#undef CUSTOM
#endif

static port io_write(port *a) {     // fd buf -> bytes written
    buf *b = BUFP(a[1]);
    port r = NUMP(write(INT(a[0]), b->d, b->len));
    drop(a[1]);
    return r;
}

static port io_read(port *a) {      // fd max -> buf
    buf *b = bnew(INT(a[1]));
    i64 n = read(INT(a[0]), b->d, b->len);
    b->len = n < 0 ? 0 : n;
    return (port)b | BUF;
}

static port io_open(port *a) {      // path flags -> fd
    port r = NUMP(open((char *)BUFP(a[0])->d, INT(a[1]), 0644));
    drop(a[0]);
    return r;
}

static port io_close(port *a) { return NUMP(close(INT(a[0]))); }

port (*pine_ffi[64])(port *) = {
    io_write, io_read, io_open, io_close,
#ifdef PINE_FFI_ENTRIES
    PINE_FFI_ENTRIES
#endif
};

static port op(u64 o, port a, port b) {
    i64 x = INT(a), y = INT(b);
    buf *p = BUFP(a), *q = BUFP(b), *c;
    port r;
    switch (o) {
    case ADD:  return NUMP(x + y);
    case SUB:  return NUMP(x - y);
    case MUL:  return NUMP((u64)x * y);
    case DIV:  return NUMP(y ? x / y : 0);
    case REM:  return NUMP(y ? x % y : 0);
    case AND:  return NUMP(x & y);
    case OR:   return NUMP(x | y);
    case XOR:  return NUMP(x ^ y);
    case SHL:  return NUMP((u64)x << (y & 63));
    case SHR:  return NUMP(x >> (y & 63));
    case EQ:   return NUMP(x == y);
    case LT:   return NUMP(x < y);
    case FADD: return fnum(flt(a) + flt(b));
    case FSUB: return fnum(flt(a) - flt(b));
    case FMUL: return fnum(flt(a) * flt(b));
    case FDIV: return fnum(flt(a) / flt(b));
    case FLT:  return NUMP(flt(a) < flt(b));
    case FRESULT: return (a & ~15ull) | FLOAT_RESULT;
    case ITOF: return fnum(x);
    case FTOI: return float_to_int(a);
    case LEN:  r = NUMP(p->len); drop(a); return r;
    case GET:  r = NUMP((u64)y < p->len ? p->d[y] : 0); drop(a); return r;
    case CAT:
        c = bnew(p->len + q->len);
        memcpy(c->d, p->d, p->len), memcpy(c->d + p->len, q->d, q->len);
        drop(a), drop(b);
        return (port)c | BUF;
    case BYTE: c = bnew(1); c->d[0] = x; return (port)c | BUF;
#ifdef PINE_EXTENSIONS
#define BUILTIN(name, code, left, right, result)
#define CUSTOM(name, code, left, right, result, fn) case name: return fn(a, b);
#include PINE_OPERATOR_LIST
#undef BUILTIN
#undef CUSTOM
#endif
    case PUSH: arg[na++ & 15] = b; return a;
    case CALL:
        if (!pine_ffi[y & 63]) die("unregistered FFI slot; rebuild the image and runtime");
        r = pine_ffi[y & 63](arg), na = 0;
        return pine_pair(a, r);
    }
    die("unknown operator");
    return ERA;
}

static void distribute_leaf(u64 slot, port value) {
    if (TAG(value) == BUF) retain(BUFP(value));
    wire(value, local.mem[slot]);
    wire(value, local.mem[slot + 1]);
    rm(slot);
    local.interactions++;
}

static int separate(cut *part) {
    for (u64 index = 0; index < part->count; index++) {
        u64 node = part->source[index], slot = 2 * node;
        port agent = local.links[node].a, value = local.links[node].b;
        if (TAG(agent) == DUP && (TAG(value) == NUM || TAG(value) == BUF)) {
            distribute_leaf(slot, value);
            return 1;
        } else if (TAG(agent) == OPR && (KIND(agent) >> 4) <= DIV &&
                   TAG(value) == NUM && TAG(local.mem[slot]) == NUM && TAG(local.mem[slot + 1]) == DUP) {
            wire(op(KIND(agent) >> 4, value, local.mem[slot]), local.mem[slot + 1]);
        } else continue;
        rm(slot);
        local.interactions++;
        return 1;
    }
    return 0;
}

static inline port rel(port p) {
    if (RAW(p) - 1 < 7) return p;
    u64 slot = local.loc[p >> 17];
    if (RAW(p) == DUP || RAW(p) == SUP) {
        u64 site = KIND(p) >> 4;
        if (local.class_epoch[site] != local.epoch) {
            local.class_epoch[site] = local.epoch;
            local.class_id[site] = ++local.labels;
            if (profiling) local.instances[site]++;
        }
        local.identity[slot >> 1] = local.class_id[site];
    } else if (RAW(p) == OPR && (local.budget > 1 || local.lane)) {
        local.identity[slot >> 1] = (uintptr_t)(local.template_nodes + 2 * (p >> 17));
    }
    return (p & 0x1FFFF) | slot << 16;
}

static inline void allocate_nodes(u64 count) {
    u64 *loc = local.loc, slot = local.fl, used = 0;
    port *mem = local.mem;
    while (used < count && slot) {
        loc[used++] = slot;
        slot = mem[slot];
    }
    local.fl = slot;
    local.allocated += count;
    if (local.lane) {
        if (used != count) die("shared allocation exceeded reservation");
        local.credit -= count;
    } else if (used < count) {
        u64 first = local.top;
        if (count - used > (pine_cap - first) / 2) die("out of memory");
        local.top += 2 * (count - used);
        for (; used < count; used++, first += 2) loc[used] = first;
    }
}

static void remap_slots(port *start, port *end, const u64 *index) {
    for (port *edge = start; edge < end; edge++) {
        if (RAW(*edge) && RAW(*edge) < LAM) continue;
        u64 target = index[*edge >> 17];
        *edge = target == UINT64_MAX ? ERA : (target << 17) | (*edge & 0x1ffff);
    }
}

static port *direct_entry(const port *def) {
    u64 nodes = def[0], pairs = def[1], count = 0;
    port body = def[2];
    while (RAW(body) == LAM && count < nodes) {
        body = def[4 + (body >> 16)];
        count++;
    }
    if (count < 2) return NULL;
    u64 *index = calloc(nodes, sizeof *index);
    if (!index) die("entry allocation failed");
    port binder = def[2];
    for (u64 pos = 0; pos < count; pos++) {
        index[binder >> 17] = UINT64_MAX;
        binder = def[4 + (binder >> 16)];
    }
    if (RAW(body) == VAR && index[body >> 17] == UINT64_MAX) {
        free(index);
        return NULL;
    }
    u64 kept = 0;
    for (u64 node = 0; node < nodes; node++)
        if (index[node] != UINT64_MAX) index[node] = kept++;
    port *entry = malloc((4 + 2 * (kept + pairs) + count) * sizeof *entry);
    if (!entry) die("entry allocation failed");
    entry[0] = count;
    entry[1] = kept;
    entry[2] = pairs;
    entry[3] = body;
    port *next = entry + 4;
    for (u64 node = 0; node < nodes; node++) {
        if (index[node] == UINT64_MAX) continue;
        *next++ = def[3 + 2 * node];
        *next++ = def[4 + 2 * node];
    }
    for (u64 pos = 0; pos < 2 * pairs; pos++) *next++ = def[3 + 2 * nodes + pos];
    binder = def[2];
    for (u64 pos = 0; pos < count; pos++) {
        *next++ = def[3 + (binder >> 16)];
        binder = def[4 + (binder >> 16)];
    }
    remap_slots(entry + 3, next, index);
    free(index);
    return entry;
}

#ifdef PINE_NATIVE_REDUCTIONS
static port native_reduce(const struct reduction *plan, port input, i64 first, port acc);
#endif

static struct loop *tail_loop(port *entry, u64 key) {
    if (!entry || (entry[0] != 3 && entry[0] != 4) || entry[2] < 2) return NULL;
    u64 nodes = entry[1], prefix = entry[0] - 3;
    const port *slots = entry + 4, *pairs = slots + 2 * nodes, *inputs = pairs + 2 * entry[2];
    if (RAW(inputs[0]) != ERA || RAW(inputs[1 + prefix]) != DUP) return NULL;
    if (prefix && (RAW(inputs[1]) != DUP || ((inputs[0] >> 8) & 6) != 6)) return NULL;
    const port *call = NULL, *test = NULL;
    for (const port *pair = pairs; pair < inputs; pair += 2) {
        if (pair[0] == PINE_REF(key) && RAW(pair[1]) == APP) {
            if (call) return NULL;
            call = pair;
        } else if (RAW(pair[0]) == NUM && KIND(pair[1]) == (OPR | LT << 4)) {
            if (test) return NULL;
            test = pair;
        }
    }
    if (!call || !test) return NULL;
    u64 wrapper = call[1] >> 16, compare = test[1] >> 16, counter = inputs[1 + prefix] >> 16;
    if (slots[wrapper] != ERA || RAW(slots[wrapper + 1]) != APP) return NULL;
    u64 extra = slots[wrapper + 1] >> 16, left = extra;
    if (prefix) {
        if (RAW(slots[extra + 1]) != APP || RAW(slots[extra]) != VAR ||
            slots[extra] >> 17 != inputs[1] >> 17) return NULL;
        left = slots[extra + 1] >> 16;
    }
    if (RAW(slots[left + 1]) != APP) return NULL;
    u64 right = slots[left + 1] >> 16;
    unsigned side = slots[counter] == (compare << 16);
    port step = slots[counter + side];
    if (slots[counter + !side] != (compare << 16) || KIND(step) != (OPR | SUB << 4)) return NULL;
    u64 update = step >> 16;
    if (RAW(slots[update]) != NUM || slots[update + 1] != (left << 16) ||
        KIND(slots[compare + 1]) != (OPR | EQ << 4)) return NULL;
    u64 negate = slots[compare + 1] >> 16;
    if (slots[negate] != PINE_NUM(0) || KIND(slots[negate + 1]) != (OPR | SWI << 4)) return NULL;
    u64 branch = slots[negate + 1] >> 16;
    if (KIND(slots[branch]) != PAIR) return NULL;
    u64 arms = slots[branch] >> 16;
    port result = entry[3], recursive = slots[arms], destination = inputs[2 + prefix];
    int routed = RAW(slots[branch + 1]) == APP;
    u64 apply = slots[branch + 1] >> 16, handler = recursive >> 16;
    if (routed) {
        if (RAW(recursive) != LAM || destination != (apply << 16) || result != ((apply + 1) << 16)) return NULL;
        destination = slots[handler];
        recursive = slots[handler + 1];
        if (destination == (right << 16)) return NULL;
    } else if (result != ((branch + 1) << 16) || RAW(destination) != DUP) return NULL;
    if (recursive != ((right + 1) << 16)) return NULL;
    u64 *index = calloc(nodes, sizeof *index);
    if (!index) die("loop index allocation failed");
    u64 control[] = { wrapper, left, right, counter, update, compare, negate, branch, arms };
    for (unsigned pos = 0; pos < sizeof control / sizeof *control; pos++)
        index[control[pos] / 2] = UINT64_MAX;
    if (routed) index[apply / 2] = index[handler / 2] = UINT64_MAX;
    if (prefix) index[extra / 2] = UINT64_MAX;
    struct loop *loop = malloc(sizeof *loop + (7 + 2 * (nodes + entry[2])) * sizeof(port));
    if (!loop) die("loop allocation failed");
    loop->limit = test[0];
    loop->delta = slots[update];
    loop->work = 7 + routed;
    loop->chain = 0;
    if (!prefix && !routed && inputs[0] == (ERA | 16) && nodes <= 74 && entry[2] == 2) {
        u64 fan = destination >> 16;
        unsigned exit = slots[fan] == ((arms + 1) << 16);
        port next = slots[fan + exit];
        u64 length = 0;
        while (length < nodes && RAW(next) == OPR && (KIND(next) >> 4) <= REM &&
               RAW(slots[next >> 16]) == NUM) {
            next = slots[(next >> 16) + 1];
            length++;
        }
        if (length && length + 10 == nodes && slots[fan + !exit] == ((arms + 1) << 16) &&
            next == (right << 16)) loop->chain = slots[fan + exit];
    }
    port *body = loop->body, *next = body + 3;
    u64 kept = 0;
    for (u64 node = 0; node < nodes; node++) {
        if (index[node]) continue;
        index[node] = kept++;
        *next++ = slots[2 * node];
        *next++ = slots[2 * node + 1];
    }
    body[0] = kept;
    body[1] = entry[2] - 2;
    for (const port *pair = pairs; pair < inputs; pair += 2) {
        if (pair == call || pair == test) continue;
        *next++ = pair[0];
        *next++ = pair[1];
    }
    body[2] = slots[right];
    *next++ = destination;
    *next++ = slots[arms + 1];
    if (prefix) {
        *next++ = inputs[1];
        *next++ = slots[extra];
    }
    remap_slots(body + 2, next, index);
    free(index);
    return loop;
}

static void pack_calls(port *entry) {
    u64 nodes = entry[1], pairs = entry[2];
    port *slots = entry + 4, *edges = slots + 2 * nodes;
    u64 *index = NULL;
    for (port *edge = edges; edge < edges + 2 * pairs; edge += 2) {
        if (RAW(edge[0]) != REF || KIND(edge[1]) != APP) continue;
        u64 key = edge[0] >> 4;
        if (!key || key >= definitions || key >= 4096 || loops[key]) continue;
#ifdef PINE_NATIVE_REDUCTIONS
        if (reductions[key].mapper) continue;
#endif
        port *callee = entries[key];
        if (!callee || callee[0] > 4 || RAW(callee[4 + 2 * (callee[1] + callee[2])]) != ERA) continue;
        u64 spine[4] = {edge[1] >> 16}, count = 1;
        if (slots[spine[0]] != ERA) continue;
        while (count < callee[0]) {
            port next = slots[spine[count - 1] + 1];
            if (KIND(next) != APP) break;
            spine[count++] = next >> 16;
        }
        if (count != callee[0]) continue;
        if (!index) {
            index = malloc(2 * nodes * sizeof *index);
            if (!index) die("call packing allocation failed");
            for (u64 slot = 0; slot < 2 * nodes; slot++) index[slot] = slot;
        }
        index[spine[0]] = UINT64_MAX;
        edge[1] = PACKED_APP | (spine[count - 1] << 16);
        if (count > 2) {
            edge[0] = PAIR | (key << 4) | (spine[1] << 16);
            slots[spine[1] + 1] = count == 4 ? slots[spine[2]] : ERA;
            if (count == 4) index[spine[2]] = spine[1] + 1;
        }
    }
    if (!index) return;
    u64 kept = 0;
    for (u64 slot = 0; slot < 2 * nodes; slot += 2) {
        if (index[slot] != slot) continue;
        index[slot] = kept;
        index[slot + 1] = kept + 1;
        slots[kept++] = slots[slot];
        slots[kept++] = slots[slot + 1];
    }
    u64 trailing = 2 * pairs + entry[0];
    memmove(slots + kept, edges, trailing * sizeof *edges);
    entry[1] = kept / 2;
    for (port *value = entry + 3; value < slots + kept + trailing; value++) {
        if (RAW(*value) && RAW(*value) < LAM) continue;
        u64 slot = *value >> 16, target = index[slot];
        if (target == UINT64_MAX) die("unexpected edge into erased wrapper");
        if (!(slot & 1) && (target & 1)) target = index[target];
        *value = KIND(*value) | (target << 16);
    }
    free(index);
}

static void select_entries(int compact) {
    if (packed_entries == compact) return;
    if (compact) {
        for (u64 key = 0; key < definitions; key++) {
            port *def = defs[key];
            for (u64 pos = 2; pos < 3 + 2 * (def[0] + def[1]); pos++)
                if (KIND(def[pos]) == PACKED_APP || KIND(def[pos]) == (LAM | (4095 << 4))) return;
        }
    }
    for (u64 key = 1; key < definitions; key++) {
        if (!entries[key] || loops[key]) continue;
        if (compact) pack_calls(entries[key]);
        else {
            free(entries[key]);
            entries[key] = direct_entry(defs[key]);
        }
    }
    packed_entries = compact;
}

static inline void instantiate(port *d) {
    local.epoch++;
    u64 nn = d[0], nr = d[1];
    port *t = d + 3, *r = t + 2 * nn;
    local.template_nodes = t;
    allocate_nodes(nn);
    for (u64 i = 0; i < nn; i++) {
        u64 slot = local.loc[i];
    #ifdef PINE_TRANSITIONS
        forget_guard(slot);
    #endif
        port first = rel(t[2 * i]);
        port second = rel(t[2 * i + 1]);
        local.mem[slot] = first;
        local.mem[slot + 1] = second;
        record(first, slot << 16);
        record(second, (slot + 1) << 16);
    }
    for (u64 i = 0; i < 2 * nr; i += 2) push(rel(r[i]), rel(r[i + 1]));
}

static void call(port *d, port a) {
    instantiate(d);
    wire(rel(d[2]), a);
}

static port unpack_call(call_view call) {
    if (local.depth + call.count > pine_cap / 2) die("demand: path overflow");
    port outer = APP | (call.slots[call.count - 1] << 16);
    local.waiting[local.depth++] = outer;
    for (unsigned pos = call.count - 1; pos; pos--) {
        u64 slot = call.slots[pos - 1];
        if (slot & 1) {
            u64 moved = mk();
            wire(moved << 16, local.mem[slot]);
            slot = moved;
        }
        wire((slot + 1) << 16, outer);
        outer = APP | (slot << 16);
        local.waiting[local.depth++] = outer;
    }
    u64 wrapper = mk();
    local.mem[wrapper] = ERA;
    wire((wrapper + 1) << 16, outer);
    port app = APP | (wrapper << 16);
    push(app, call.callee);
    return app;
}

#ifdef PINE_TRANSITIONS
static _Atomic u64 transition_hits, transition_stops, transition_entries, transition_fields;
static u64 first_advance_hits, last_advance_hits;

static void observe_entry(u64 key, u64 arity, const port *inputs, port result) {
    if (key >= sizeof demand_rules / sizeof *demand_rules) return;
    if (observed_heap == local.mem && RAW(result) == VAR &&
        (demand_transfer[key][0][0] || demand_transfer[key][1][0])) {
        u64 node = local.loc[result >> 17] >> 1;
        atomic_store_explicit(&case_sites[node % CASE_SITES], (node << 32) | (key + 1), memory_order_release);
    }
    if (!profiling) return;
    const unsigned char *rule = demand_rules[key];
    if (!arity || arity != rule[0]) return;
    atomic_fetch_add_explicit(&transition_entries, 1, memory_order_relaxed);
    local.observation.pending = 0;
    unsigned fields = 0, pending = 0;
    for (unsigned pos = 0; pos < arity; pos++) {
        unsigned tag = rule[1 + 2 * pos];
        if (!tag) continue;
        port input = inputs[pos + 1];
        if (KIND(input) != (CASE | 2 << 4)) return;
        local.observation.slots[pos] = local.loc[input >> 17];
        local.observation.tags[pos] = tag;
        pending |= 1u << pos;
        fields |= rule[2 + 2 * pos] << (2 * pos);
    }
    local.observation.fields = fields;
    local.observation.pending = pending;
}

static inline void observe_case(u64 slot, u64 tag) {
    if (!local.observation.pending) return;
    for (unsigned pos = 0; pos < 3; pos++) {
        unsigned bit = 1u << pos;
        if (!(local.observation.pending & bit) || local.observation.slots[pos] != slot) continue;
        if (tag != local.observation.tags[pos]) {
            local.observation.pending = 0;
            atomic_fetch_add_explicit(&transition_stops, 1, memory_order_relaxed);
        } else if (!(local.observation.pending &= ~bit)) {
            atomic_fetch_add_explicit(&transition_hits, 1, memory_order_relaxed);
            atomic_fetch_add_explicit(&transition_fields, __builtin_popcount(local.observation.fields), memory_order_relaxed);
        }
        return;
    }
}
#endif

static inline void enter_packed(port app, port peer) {
    u64 key = KIND(peer) >> 4, last = app >> 16;
    port *entry = entries[key], *body = entry + 1;
    port *inputs = body + 3 + 2 * (body[0] + body[1]);
    if (profiling) {
        local.expansions[key]++;
        local.packed_calls++;
        local.direct_calls++;
        local.skipped_binders += entry[0];
    }
    instantiate(body);
#ifdef PINE_TRANSITIONS
    observe_entry(key, entry[0] - 1, inputs, body[2]);
#endif
    if (entry[0] > 2) {
        u64 first = peer >> 16;
        wire(local.mem[first], rel(inputs[1]));
        if (entry[0] == 4) wire(local.mem[first + 1], rel(inputs[2]));
        rm(first);
    }
    wire(local.mem[last], rel(inputs[entry[0] - 1]));
    wire(rel(body[2]), local.mem[last + 1]);
    rm(last);
    local.interactions += entry[0];
}

static void enter(u64 key, port app) {
    port *entry = entries[key];
    if (!entry || RAW(app) != APP || local.depth < entry[0] - 1) return call(defs[key], app);
    u64 count = entry[0], slot = app >> 16;
    for (u64 pos = 1; pos < count; pos++) {
        port outer = local.waiting[local.depth - pos];
        if (RAW(outer) != APP || local.mem[slot + 1] != outer) return call(defs[key], app);
        slot = outer >> 16;
    }
    port *body = entry + 1, *inputs = body + 3 + 2 * (body[0] + body[1]);
    if (profiling) {
        local.direct_calls++;
        local.skipped_binders += count;
    }
#ifdef PINE_NATIVE_REDUCTIONS
    const struct reduction *plan = &reductions[key];
    if (plan->mapper && local.mem[app >> 16] == ERA && local.depth < pine_cap / 2) {
        u64 counter = local.waiting[local.depth - (count - 2)] >> 16;
        port number = local.mem[counter];
        port input = count == 4 ? local.mem[local.waiting[local.depth - 1] >> 16] : plan->prefix;
        if (RAW(number) == NUM && INT(number) > INT(plan->limit) &&
            RAW(input) == NUM && RAW(local.mem[slot]) == NUM) {
            local.mem[slot] = native_reduce(plan, input, INT(number), local.mem[slot]);
            local.mem[counter] = plan->limit;
            if (profiling) local.tail_reuses++;
            push(app, PINE_REF(key));
            local.waiting[local.depth++] = app;
            return;
        }
    }
#endif
    struct loop *loop = loops[key];
    if (loop && local.mem[app >> 16] == ERA && local.depth < pine_cap / 2) {
        u64 left = local.waiting[local.depth - (count - 2)] >> 16;
        port number = local.mem[left];
        if (RAW(number) == NUM && INT(number) > INT(loop->limit)) {
            if (profiling) local.tail_reuses++;
            if (loop->chain && local.budget <= 1 && RAW(local.mem[slot]) == NUM) {
                port next = loop->chain, value = local.mem[slot];
                do {
                    port *operands = entry + 4 + (next >> 16);
                    value = op(KIND(next) >> 4, value, operands[0]);
                    next = operands[1];
                } while (RAW(next) == OPR);
                local.mem[slot] = value;
                local.interactions += entry[1] - 9;
                local.epoch++;
            } else {
                port *residual = loop->body, *ends = residual + 3 + 2 * (residual[0] + residual[1]);
                instantiate(residual);
                wire(local.mem[slot], rel(ends[0]));
                wire(ERA, rel(ends[1]));
                wire(slot << 16, rel(residual[2]));
                if (count == 4) {
                    u64 extra = local.waiting[local.depth - 1] >> 16;
                    wire(local.mem[extra], rel(ends[2]));
                    wire(extra << 16, rel(ends[3]));
                }
            }
            local.mem[left] = op(SUB, number, loop->delta);
            push(app, PINE_REF(key));
            local.waiting[local.depth++] = app;
            local.interactions += count + loop->work;
            return;
        }
    }
    instantiate(body);
#ifdef PINE_TRANSITIONS
    observe_entry(key, count - 1, inputs, body[2]);
#endif
    slot = app >> 16;
    for (u64 pos = 0; pos < count; pos++) {
        wire(local.mem[slot], rel(inputs[pos]));
        if (pos + 1 == count) wire(rel(body[2]), local.mem[slot + 1]);
        rm(slot);
        if (pos + 1 < count) slot = local.waiting[--local.depth] >> 16;
    }
    local.interactions += count;
}

static inline void unpack_fields(u64 payload, u64 split, int shared) {
    for (unsigned side = 0; side < 2; side++) {
        port field = local.mem[payload + side], dest = local.mem[split + side];
        if (KIND(field) == PAIR && RAW(dest) == SELECT)
            unpack_fields(field >> 16, dest >> 16, shared);
        else wire(field, dest);
    }
    release_node(payload, shared);
    release_node(split, shared);
}

static void run(u64 root);
static void shared_start(void);
static void shared_stop(void);
static int pipeline_enabled(void);
static void try_shared_fan(port agent);
static int shared_reserve(void);
static void start_tracking(const char *modal) {
    modal_start(modal);
#ifdef PINE_TRANSITIONS
    local.observation.pending = 0;
    transition_hits = transition_stops = transition_entries = transition_fields = 0;
    observed_heap = (profiling || modal_gated) && modal_advance ? local.mem : NULL;
    if (observed_heap) {
        for (unsigned index = 0; index < CASE_SITES; index++) atomic_store(&case_sites[index], 0);
        memset(projections, 0, sizeof projections);
        producer_vetoes = 0;
    }
#endif
}

#include "parallel.h"

// Each slot is read just before it is linked: an earlier link may have changed it.
enum { SERIAL_STREAK = 64, SERIAL_SLICE = 32768 };

#ifdef PINE_SCANS
static void scan_step(port agent, port value, port state, unsigned code, int shared) {
    u64 header = state >> 16, node = agent >> 16, slots[64];
    i64 args[64];
    unsigned count = scans[code].count, pending = INT(local.mem[header]);
    port fields = local.mem[header + 1];
    for (unsigned index = 0; index < count; index++) {
        u64 slot = fields >> 16;
        slots[index] = slot;
        if (index == pending) local.mem[slot] = value;
        port field = local.mem[slot];
        args[index] = TAG(field) == NUM ? INT(field) : TAG(field) == BUF ? (i64)field : INT64_MIN + (i64)index;
        fields = local.mem[slot + 1];
    }
    i64 result = scans[code].run(code, args);
    if (missing_input(result)) {
        unsigned index = result - INT64_MIN;
        port source = local.mem[slots[index]];
        local.mem[slots[index]] = ERA;
        local.mem[header] = NUMP(index);
        wire(agent, source);
    } else {
        wire(NUMP(result), local.mem[node + 1]);
        for (unsigned index = 0; index < count; index++) {
            wire(ERA, local.mem[slots[index]]);
            release_node(slots[index], shared);
        }
        release_node(header, shared);
        release_node(node, shared);
    }
}
#endif

static inline __attribute__((always_inline)) port reduce_loop(u64 root, int parallel, port repeat) {
    u64 it = 0, started = local.interactions;
    port previous = 0;
    unsigned streak = 0;
    u64 peak = 0, valley = 0, sample = 0;
        for (; local.depth || TAG(local.mem[root]) == VAR || TAG(local.mem[root]) == REF ||
            (parallel && TAG(local.mem[root]) == FUTURE); it++) {
        if (repeat && local.interactions - started + it >= SERIAL_SLICE) break;
        if (parallel == 2) {
            if (!(it & 1023) && (async_fans ? atomic_load_explicit(&collect_requested, memory_order_relaxed) : it == 65536)) {
                local.round_full = it == 65536;
                break;
            }
            if (local.credit < max_nodes + 4 && !shared_reserve()) break;
        } else if (local.allocated >= local.threshold) sweep(1);
    #ifdef PINE_TRANSITIONS
        if (parallel == 1 && modal_gated && modal_state.depth && local.depth <= modal_state.depth)
            modal_state.depth = 0;
    #endif
        pair next = demand(root, parallel);
        port a = next.a, b = next.b;
        if (!b) break;
        if (parallel == 1 && linear_enabled && !root) {
            if (local.depth < valley) peak = valley = local.depth;
            if (local.depth > peak) peak = local.depth;
            if (peak >= 128 && peak >= valley + 64 && local.depth + 16 < peak &&
                ((KIND(a) == (CASE | 2 << 4) && RAW(b) == PAIR) ||
                 (RAW(a) == APP && RAW(b) == LAM && peak >= 256))) {
                peak = valley = local.depth;
                u64 work = local.interactions + it - sample;
                int repeated = sample != 0;
                sample = local.interactions + it;
                if (repeated && work >= 4096 && pipeline(root, work)) continue;
            }
        }
        if (parallel && TAG(b) == FUTURE) {
            if (TAG(a) != VAR) local.waiting[local.depth++] = a;
            if (!resolve_future(a, b)) break;
            continue;
        }
        port packed = packed_ref(next);
        if (packed) b = packed;
        if (TAG(b) == REF) {
            if (repeat && b != repeat) {
                if (TAG(a) != VAR) {
                    if (local.depth == pine_cap / 2) die("demand: path overflow");
                    local.waiting[local.depth++] = a;
                }
                break;
            }
            if (parallel == 2) local.recent[local.epoch & 15] = b;
            if (strict_call(a, b, parallel, packed != 0)) continue;
            if (packed) enter_packed(a, next.b);
            else {
                if (profiling) local.expansions[b >> 4]++;
                enter(b >> 4, a);
            }
            if (parallel == 1 && choosing_pool && !local.sample_slot && !local.stream_width) {
                streak = b == previous ? streak + 1 : 1;
                previous = b;
                if (streak >= SERIAL_STREAK && (!linear_enabled || local.depth < 32 ||
                    (local.depth < 128 && KIND(local.waiting[local.depth - 16]) != (CASE | 2 << 4)))) {
                    local.interactions += it + 1;
                    return b;
                }
            }
            continue;
        }
        if (parallel == 2 && TAG(a) == OPR && TAG(local.mem[a >> 16]) == FUTURE &&
            !lane_join(local.mem[a >> 16] >> 4)) {
            local.waiting[local.depth++] = a;
            break;
        }
        if (parallel == 2 && local.claim && RAW(a) == DUP) {
            int exposed = expose_fan(a, b);
            if (exposed < 0) break;
            if (exposed) continue;
        }
        if (KIND(a) == (OPR | (STRICT_PAIR << 4))) {
            u64 wrapper = a >> 16, state = local.mem[wrapper];
            unsigned first = (state >> 4) & 31, job = (state >> 9) & 31;
            u64 left = local.waiting[local.depth - first] >> 16;
            if (job && !join_operand(local.waiting[local.depth - job] >> 16)) {
                local.waiting[local.depth++] = a;
                break;
            }
            port ref = (state >> 14) << 4 | REF;
            local.mem[wrapper] = ERA;
            local.mem[left] = b;
            port app = APP | (wrapper << 16);
            push(app, ref);
            local.waiting[local.depth++] = app;
            continue;
        }
        if (parallel && (local.pending || local.sample_slot || local.last) && TAG(a) == OPR &&
            !join_operand(a >> 16)) {
            local.waiting[local.depth++] = a;
            break;
        }
        u64 blocked_ticket = 0;
        if (modal_advance && parallel == 1 && shared_mode && !local.lane && !local.worker_id &&
            RAW(a) == DUP && RAW(b) == PAIR && modal_retry(a, &b, &blocked_ticket)) {
#ifdef PINE_TRANSITIONS
            if (profiling) {
                last_advance_hits = atomic_load_explicit(&transition_hits, memory_order_relaxed);
                if (modal_state.advances == 1) first_advance_hits = last_advance_hits;
            }
#endif
            continue;
        }
        if (RAW(a) != DUP && modal_handle(b)) b = modal_open(b, parallel == 2);
        if (RAW(b) >= CON && TAG(a) < TAG(b)) { port t = a; a = b; b = t; }
        u64 x = a >> 16, y = b >> 16;
        if (RAW(a) < CON) drop(a), drop(b);
        else if (RAW(b) >= CON) {
            if (RAW(a) == CASE && RAW(b) == PAIR) {
                u64 count = KIND(a) >> 4, tag = KIND(b) >> 4;
                if (!count || tag > count || (!tag && count != 1)) die("invalid constructor tag");
#ifdef PINE_TRANSITIONS
                observe_case(x, tag);
#endif
                if (tag) tag--;
                port handlers = local.mem[x];
                while (count > 1) {
                    u64 left = count / 2, side = tag >= left;
                    if (side) tag -= left;
                    count = side ? count - left : left;
                    if (KIND(handlers) == PAIR) {
                        u64 slot = handlers >> 16;
                        wire(ERA, local.mem[slot + !side]);
                        handlers = local.mem[slot + side];
                        release_node(slot, parallel == 2);
                    } else {
                        u64 split = allocate_node(parallel == 2);
                        local.mem[split + !side] = ERA;
                        wire(SELECT | split << 16, handlers);
                        handlers = (split + side) << 16;
                    }
                }
                if (RAW(handlers) == LAM) {
                    u64 handler = handlers >> 16;
                    port binder = local.mem[handler];
                    if (RAW(binder) == SELECT) unpack_fields(y, binder >> 16, parallel == 2);
                    else wire(PAIR | y << 16, binder);
                    wire(local.mem[handler + 1], local.mem[x + 1]);
                    release_node(handler, parallel == 2);
                    release_node(x, parallel == 2);
                } else {
                    wire(PAIR | y << 16, x << 16);
                    wire(APP | x << 16, handlers);
                }
                continue;
            }
            if ((RAW(a) == LAM && RAW(b) == APP) || (RAW(a) == APP && RAW(b) == LAM) ||
                (RAW(a) == PAIR && RAW(b) == SELECT) || (RAW(a) == SELECT && RAW(b) == PAIR) ||
                (TAG(a) == DUP && TAG(b) == DUP && RAW(a) != RAW(b) &&
                 local.identity[x >> 1] == local.identity[y >> 1])) {
                wire(local.mem[x], local.mem[y]);
                wire(local.mem[x + 1], local.mem[y + 1]);
            } else {
                if (profiling) {
                    profile_fan(a, b);
                    profile_fan(b, a);
                }
                u64 p = allocate_node(parallel == 2), q = allocate_node(parallel == 2);
                u64 r = allocate_node(parallel == 2), s = allocate_node(parallel == 2);
                if (blocked_ticket) {
                    modal_inherit(blocked_ticket, RAW(a) == PAIR ? r : p);
                    modal_inherit(blocked_ticket, RAW(a) == PAIR ? s : q);
                }
                local.mem[p] = r << 16, local.mem[r] = p << 16;
                local.mem[p + 1] = s << 16, local.mem[s] = (p + 1) << 16;
                local.mem[q] = (r + 1) << 16, local.mem[r + 1] = q << 16;
                local.mem[q + 1] = (s + 1) << 16, local.mem[s + 1] = (q + 1) << 16;
                wire(relocate_agent(b, p, positive_aux(a, 0)), local.mem[x]);
                wire(relocate_agent(b, q, positive_aux(a, 1)), local.mem[x + 1]);
                wire(relocate_agent(a, r, positive_aux(b, 0)), local.mem[y]);
                wire(relocate_agent(a, s, positive_aux(b, 1)), local.mem[y + 1]);
            }
            release_node(x, parallel == 2);
            release_node(y, parallel == 2);
        } else if (RAW(a) == OPR && ISVAL(b)) {
            u64 o = a >> 4 & 0x7FF;
            port c = local.mem[x];
#ifdef PINE_SCANS
            if (scans[o].count) {
                scan_step(a, b, c, o, parallel == 2);
                continue;
            }
#endif
            if (parallel && o == PUBLISH) {
                publish(c, b);
                wire(b, local.mem[x + 1]);
                release_node(x, parallel == 2);
            } else if (o == SWI) {
                u64 side = b >> 4 != 0;
                if (KIND(c) == PAIR) {
                    u64 arms = c >> 16;
                    wire(ERA, local.mem[arms + !side]);
                    wire(local.mem[arms + side], local.mem[x + 1]);
                    release_node(arms, parallel == 2);
                } else {
                    u64 split = allocate_node(parallel == 2);
                    local.mem[split + !side] = ERA;
                    wire((split + side) << 16, local.mem[x + 1]);
                    wire(SELECT | split << 16, c);
                }
                release_node(x, parallel == 2);
            } else if (ISVAL(c)) {
                wire(a & FLIP << 4 ? op(o, c, b) : op(o, b, c), local.mem[x + 1]);
                release_node(x, parallel == 2);
            } else local.mem[x] = b, wire(a ^ FLIP << 4, c);
        } else {
            if (TAG(b) == BUF) retain(BUFP(b));
            wire(b, local.mem[x]);
            wire(b, local.mem[x + 1]);
            release_node(x, parallel == 2);
        }
    }
    local.interactions += it;
    return 0;
}

static inline __attribute__((always_inline)) void reduce(u64 root, int parallel) {
    port repeat;
    while ((repeat = reduce_loop(root, parallel, 0))) {
        serial_slices++;
        reduce_loop(root, 0, repeat);
    }
}

#include "shared.h"

static void run(u64 root) {
    if (local.budget > 1 || local.pending || local.remote) reduce(root, 1);
    else reduce(root, 0);
    if (local.blocked) return;
    while (local.pending) if (!join_operand(local.outstanding[local.pending - 1]->slot)) return;
    if (local.worker_id) return;
    if (TAG(local.mem[root]) >= CON) {
        u64 node = local.mem[root] >> 16;
        local.links[node >> 1].a = 0;
        run(node);
        run(node + 1);
    }
}

void pine_load(const port *im) {
    current = &primary;
    program_argc = 0;
    program_argv = NULL;
#ifdef PINE_FFI_RESET
    PINE_FFI_RESET();
#endif
    if (local.mem) {
        sweep(0);
        drop(local.mem[0]);
        for (u64 index = 0; index < na && index < 16; index++) drop(arg[index]);
        modal_reset();
        for (u64 index = 0; index < definitions; index++) {
            free(defs[index]);
            free(entries[index]);
            free(loops[index]);
        }
        free(entries);
        free(loops);
        for (u64 index = 0; index < literal_count; index++) free(literals[index]);
        free(defs);
        free(literals);
    }
    u64 nd = *im++, nb = *im++, mx = 0;
    if (pine_cap < 4 || pine_cap % 2) die("invalid heap size");
    definitions = nd;
    packed_entries = 0;
    profiling = getenv("PINE_PROFILE") != NULL;
    prepare_demand(nd);
    literal_count = nb;
    literals = malloc(nb * sizeof *literals);
    for (u64 i = 0; i < nb; i++) {
        u64 n = *im++;
        literals[i] = bnew(n), literals[i]->rc = UINT64_MAX;
        memcpy(literals[i]->d, im, n), im += (n + 7) / 8;
    }
    defs = malloc(nd * sizeof *defs);
    entries = calloc(nd, sizeof *entries);
    loops = calloc(nd, sizeof *loops);
    if (!entries || !loops) die("entry allocation failed");
    for (u64 i = 0; i < nd; i++) {
        u64 n = 3 + 2 * (im[0] + im[1]);
        port *d = defs[i] = malloc(n * 8);
        if (im[0] > mx) mx = im[0];
        for (u64 j = 0; j < n; j++, im++)
            d[j] = j > 1 && TAG(*im) == BUF ? (port)literals[*im >> 4] | BUF : *im;
        if (i) {
            entries[i] = direct_entry(d);
            loops[i] = tail_loop(entries[i], i);
        }
    }
    max_nodes = mx;
    free(local.mem), free(local.loc);
    local.mem = calloc(pine_cap, 8), local.loc = malloc(mx * 8);
    if (!local.mem || (mx && !local.loc)) die("heap allocation failed");
    local.top = 2, local.fl = na = 0;
    local.allocated = local.collections = local.reclaimed = 0;
    schedule_collection();
}

int pine_options(int argc, char **argv) {
    int timing = argc > 0 && !strcmp(argv[0], "-s");
    int start = timing;
    if (start < argc && !strcmp(argv[start], "--")) start++;
    program_argc = argc - start;
    program_argv = argv + start;
    return timing;
}

port pine_run(void) {
    u64 n = mk();
    local.mem[n] = TOK, local.mem[n + 1] = 0, local.mem[0] = (n + 1) << 16;
    push(REF, APP | n << 16);
    local.interactions = 0;
    const char *packing = getenv("PINE_PACK");
    select_entries(!packing || strcmp(packing, "0"));
    const char *modal = getenv("PINE_MODAL");
    modal_admission = modal && !strcmp(modal, "1");
    start_workers(modal);
    run(0);
    stop_workers();
#ifdef PINE_TRANSITIONS
    if (profiling) fprintf(stderr, "transitions entries=%llu hits=%llu stops=%llu fields=%llu\n",
        atomic_load(&transition_entries), atomic_load(&transition_hits), atomic_load(&transition_stops), atomic_load(&transition_fields));
    if (profiling && modal_state.advances)
        fprintf(stderr, "transition-hits-at-advance first=%llu last=%llu\n", first_advance_hits, last_advance_hits);
    if (profiling && observed_heap)
        fprintf(stderr, "projection direct=%llu downstream=%llu guarded=%llu recursive=%llu unknown=%llu vetoed=%llu\n",
            projections[1], projections[2], projections[3], projections[4], projections[0], producer_vetoes);
    observed_heap = NULL;
#endif
    if (profiling && modal_state.arena)
        fprintf(stderr, "modal=%s snapshots=%llu conversions=%llu advances=%llu deferred=%llu cells=%llu floor=%llu\n",
                modal, modal_state.snapshots, modal_state.conversions, modal_state.advances,
                modal_state.deferred, modal_state.used, modal_state.floor);
    pine_itrs += local.interactions;
    report_demand();
    return local.mem[0];
}

void pine_show(FILE *f, port p) {
    u64 t = TAG(p), v = p >> 16;
    if (t == VAR) fprintf(f, "x%lld", (long long)(v < local.mem[v] >> 16 ? v : local.mem[v] >> 16));
    else if (t == ERA) fputc('*', f);
    else if (t == NUM) fprintf(f, "%lld", (long long)INT(p));
    else if (t == FLOAT_RESULT) fprintf(f, "%.16g", flt(p));
    else if (t == BUF) {
        buf *value = BUFP(p);
        fputc('"', f);
        fwrite(value->d, 1, value->len, f);
        fputc('"', f);
    }
    else if (t == TOK) fputc('!', f);
    else if (t == REF) fprintf(f, "@%lld", (long long)(p >> 4));
    else {
        fputc("({$"[t - CON], f), pine_show(f, local.mem[v]), fputc(' ', f);
        pine_show(f, local.mem[v + 1]), fputc(")})"[t - CON], f);
    }
}
