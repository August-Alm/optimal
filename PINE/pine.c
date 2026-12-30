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
    u64 top, fl, allocated, threshold, collections, reclaimed, interactions;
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
    struct task *outstanding[MAX_WORKERS];
    struct task *blocked;
    int remote;
    u64 instances[4096], crossings[4096][3], class_id[4096], class_epoch[4096];
};
static _Thread_local struct reducer primary, *current;
#define local (*current)

static void die(const char *s) { fprintf(stderr, "pine: %s\n", s); exit(1); }

static inline u64 allocate_node(int reserved) {
    local.allocated++;
    if (local.fl) {
        u64 n = local.fl;
        local.fl = local.mem[n];
        if (reserved) local.credit--;
        return n;
    }
    if (reserved) die("shared allocation exceeded reservation");
    if (local.top == pine_cap) die("out of memory");
    return (local.top += 2) - 2;
}

static inline u64 mk(void) { return allocate_node(local.lane); }

static inline void release_node(u64 n, int reserved) {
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

static int separate(cut *part) {
    for (u64 index = 0; index < part->count; index++) {
        u64 node = part->source[index], slot = 2 * node;
        port agent = local.links[node].a, value = local.links[node].b;
        if (TAG(agent) == DUP && (TAG(value) == NUM || TAG(value) == BUF)) {
            if (TAG(value) == BUF) retain(BUFP(value));
            wire(value, local.mem[slot]);
            wire(value, local.mem[slot + 1]);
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

static void call(port *d, port a) {
    local.epoch++;
    u64 nn = d[0], nr = d[1];
    port *t = d + 3, *r = t + 2 * nn;
    allocate_nodes(nn);
    for (u64 i = 0; i < nn; i++) {
        u64 slot = local.loc[i];
        port first = rel(t[2 * i]);
        port second = rel(t[2 * i + 1]);
        local.mem[slot] = first;
        local.mem[slot + 1] = second;
        record(first, slot << 16);
        record(second, (slot + 1) << 16);
    }
    for (u64 i = 0; i < 2 * nr; i += 2) push(rel(r[i]), rel(r[i + 1]));
    wire(rel(d[2]), a);
}

static void run(u64 root);
static void shared_start(void);
static void shared_stop(void);
static int pipeline_enabled(void);
static void try_shared_fan(port agent);
static int shared_reserve(void);
#include "parallel.h"

// Each slot is read just before it is linked: an earlier link may have changed it.
enum { SERIAL_STREAK = 64, SERIAL_SLICE = 32768 };

static inline __attribute__((always_inline)) port reduce_loop(u64 root, int parallel, port repeat) {
    u64 it = 0;
    port previous = 0;
    unsigned streak = 0;
    u64 peak = 0, valley = 0, sample = 0;
        for (; local.depth || TAG(local.mem[root]) == VAR || TAG(local.mem[root]) == REF ||
            (parallel && TAG(local.mem[root]) == FUTURE); it++) {
        if (repeat && it == SERIAL_SLICE) break;
        if (parallel == 2) {
            if (!(it & 1023) && (async_fans ? atomic_load_explicit(&collect_requested, memory_order_relaxed) : it == 65536)) break;
            if (local.credit < max_nodes + 4 && !shared_reserve()) break;
        } else if (local.allocated >= local.threshold) sweep(1);
        pair next = demand(root, parallel);
        port a = next.a, b = next.b;
        if (!b) break;
        if (parallel == 1 && linear_enabled && !root) {
            if (local.depth < valley) peak = valley = local.depth;
            if (local.depth > peak) peak = local.depth;
            if (peak >= 256 && peak >= valley + 128 && local.depth + 32 < peak && RAW(a) == APP && RAW(b) == LAM) {
                peak = valley = local.depth;
                u64 work = it - sample;
                int repeated = sample != 0;
                sample = it;
                if (repeated && work >= 4096 && pipeline(root, work)) continue;
            }
        }
        if (parallel && TAG(b) == FUTURE) {
            if (TAG(a) != VAR) local.waiting[local.depth++] = a;
            if (!resolve_future(a, b)) break;
            continue;
        }
        if (TAG(b) == REF) {
            if (repeat && b != repeat) {
                if (TAG(a) != VAR) {
                    if (local.depth == pine_cap / 2) die("demand: path overflow");
                    local.waiting[local.depth++] = a;
                }
                break;
            }
            if (parallel == 2) local.recent[local.epoch & 15] = b;
            if (parallel == 1 && !shared_mode && local.budget > 1 && strict_call(a, b)) continue;
            if (profiling) local.expansions[b >> 4]++;
            call(defs[b >> 4], a);
            if (parallel == 1 && choosing_pool && !local.sample_slot && !local.stream_width) {
                streak = b == previous ? streak + 1 : 1;
                previous = b;
                if (streak >= SERIAL_STREAK && (!linear_enabled || local.depth < 128)) {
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
        if (parallel && KIND(a) == (OPR | (STRICT_PAIR << 4))) {
            u64 wrapper = a >> 16, left = local.mem[wrapper + 1] >> 16;
            if (!join_operand(local.mem[left + 1] >> 16)) {
                local.waiting[local.depth++] = a;
                break;
            }
            port ref = local.mem[wrapper];
            local.mem[wrapper] = ERA;
            local.mem[left] = b;
            if (profiling) local.expansions[ref >> 4]++;
            call(defs[ref >> 4], APP | (wrapper << 16));
            continue;
        }
        if (parallel && (local.pending || local.sample_slot || local.last) && TAG(a) == OPR &&
            !join_operand(a >> 16)) {
            local.waiting[local.depth++] = a;
            break;
        }
        if (RAW(b) >= CON && TAG(a) < TAG(b)) { port t = a; a = b; b = t; }
        u64 x = a >> 16, y = b >> 16;
        if (RAW(a) < CON) drop(a), drop(b);
        else if (RAW(b) >= CON) {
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
            if (parallel && o == PUBLISH) {
                publish(c, b);
                wire(b, local.mem[x + 1]);
                release_node(x, parallel == 2);
            } else if (o == SWI) {
                u64 k = b >> 4 != 0, u = allocate_node(parallel == 2);
                local.mem[u + !k] = ERA;
                wire((u + k) << 16, local.mem[x + 1]);
                wire(SELECT | u << 16, local.mem[x]);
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
#ifdef PINE_FFI_RESET
    PINE_FFI_RESET();
#endif
    if (local.mem) {
        sweep(0);
        drop(local.mem[0]);
        for (u64 index = 0; index < na && index < 16; index++) drop(arg[index]);
        for (u64 index = 0; index < definitions; index++) free(defs[index]);
        for (u64 index = 0; index < literal_count; index++) free(literals[index]);
        free(defs);
        free(literals);
    }
    u64 nd = *im++, nb = *im++, mx = 0;
    if (pine_cap < 4 || pine_cap % 2) die("invalid heap size");
    definitions = nd;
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
    for (u64 i = 0; i < nd; i++) {
        u64 n = 3 + 2 * (im[0] + im[1]);
        port *d = defs[i] = malloc(n * 8);
        if (im[0] > mx) mx = im[0];
        for (u64 j = 0; j < n; j++, im++)
            d[j] = j > 1 && TAG(*im) == BUF ? (port)literals[*im >> 4] | BUF : *im;
    }
    max_nodes = mx;
    free(local.mem), free(local.loc);
    local.mem = calloc(pine_cap, 8), local.loc = malloc(mx * 8);
    if (!local.mem || (mx && !local.loc)) die("heap allocation failed");
    local.top = 2, local.fl = na = 0;
    local.allocated = local.collections = local.reclaimed = 0;
    schedule_collection();
}

port pine_run(void) {
    u64 n = mk();
    local.mem[n] = TOK, local.mem[n + 1] = 0, local.mem[0] = (n + 1) << 16;
    push(REF, APP | n << 16);
    local.interactions = 0;
    start_workers();
    run(0);
    stop_workers();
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
