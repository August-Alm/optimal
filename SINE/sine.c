#include "sine_ops.h"
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef struct { port a, b; } pair;

#define KIND(p)  ((p) & 0xFFFF)
#define ISVAL(p) (TAG(p) - NUM < 3)     // NUM, BUF or TOK

u64 sine_cap = 1ull << 28, sine_itrs;
static port *mem, **defs, arg[16];
static u64 *loc, top, fl, na;

static void die(const char *s) { fprintf(stderr, "sine: %s\n", s); exit(1); }

static inline u64 mk(void) {
    if (fl) { u64 n = fl; fl = mem[n]; return n; }
    if (top == sine_cap) die("out of memory");
    return (top += 2) - 2;
}

static inline void rm(u64 n) { mem[n] = fl; fl = n; }

port sine_pair(port first, port second) {
    u64 node = mk();
    mem[node] = first;
    mem[node + 1] = second;
    return CON | node << 16;
}

#include "scheduler.h"

static inline void wire(port a, port b) {
    if (!TAG(a)) mem[a >> 16] = b;
    if (!TAG(b)) mem[b >> 16] = a;
    push(a, b);
}

#ifdef SINE_EXTENSIONS
#include SINE_EXTENSIONS
#define BUILTIN(name, code, left, right, result) _Static_assert(name == code, "wrong builtin code");
#define CUSTOM(name, code, left, right, result, fn) \
    _Static_assert(code >= 64 && code < FLIP, "invalid custom opcode"); enum { name = code };
#include SINE_OPERATOR_LIST
#undef BUILTIN
#undef CUSTOM
#endif

static inline double flt(port p) { double d; p &= ~15ull; memcpy(&d, &p, 8); return d; }
static inline port fnum(double d) {
    port p;
    memcpy(&p, &d, 8);
    return (p & ~15ull) | NUM;
}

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

port (*sine_ffi[64])(port *) = {
    io_write, io_read, io_open, io_close,
#ifdef SINE_FFI_ENTRIES
    SINE_FFI_ENTRIES
#endif
};

static port op(u64 o, port a, port b) {
    i64 x = INT(a), y = INT(b);
    buf *p = BUFP(a), *q = BUFP(b), *c;
    port r;
    u64 n;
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
    case ITOF: return fnum(x);
    case FTOI: return NUMP((i64)flt(a));
    case LEN:  r = NUMP(p->len); drop(a); return r;
    case GET:  r = NUMP((u64)y < p->len ? p->d[y] : 0); drop(a); return r;
    case CAT:
        c = bnew(p->len + q->len);
        memcpy(c->d, p->d, p->len), memcpy(c->d + p->len, q->d, q->len);
        drop(a), drop(b);
        return (port)c | BUF;
    case BYTE: c = bnew(1); c->d[0] = x; return (port)c | BUF;
#ifdef SINE_EXTENSIONS
#define BUILTIN(name, code, left, right, result)
#define CUSTOM(name, code, left, right, result, fn) case name: return fn(a, b);
#include SINE_OPERATOR_LIST
#undef BUILTIN
#undef CUSTOM
#endif
    case PUSH: arg[na++ & 15] = b; return a;
    case CALL:
        if (!sine_ffi[y & 63]) die("unregistered FFI slot; rebuild the image and runtime");
        r = sine_ffi[y & 63](arg), na = 0, n = mk();
        mem[n] = a, mem[n + 1] = r;
        return CON | n << 16;
    }
    die("unknown operator");
    return ERA;
}

static inline port rel(port p) {
    if (TAG(p) == DUP) {
        u64 site = KIND(p) >> 4;
        if (class_epoch[site] != epoch) {
            class_epoch[site] = epoch;
            class_id[site] = ++labels;
            if (profiling) instances[site]++;
        }
        identity[loc[p >> 17] >> 1] = class_id[site];
    }
    return TAG(p) - 1 < 7 ? p : KIND(p) | (loc[p >> 17] + (p >> 16 & 1)) << 16;
}

static void call(port *d, port a) {
    epoch++;
    u64 nn = d[0], nr = d[1];
    port *t = d + 3, *r = t + 2 * nn;
    for (u64 i = 0; i < nn; i++) loc[i] = mk();
    for (u64 i = 0; i < 2 * nn; i++) {
        u64 slot = loc[i / 2] + (i & 1);
        mem[slot] = rel(t[i]);
        record(mem[slot], slot << 16);
    }
    for (u64 i = 0; i < 2 * nr; i += 2) push(rel(r[i]), rel(r[i + 1]));
    wire(rel(d[2]), a);
}

// Each slot is read just before it is linked: an earlier link may have changed it.
static void run(u64 root) {
    u64 it = 0;
    for (; depth || TAG(mem[root]) == VAR || TAG(mem[root]) == REF; it++) {
        pair next = demand(root);
        port a = next.a, b = next.b;
        if (!b) break;
        if (TAG(b) == REF) {
            if (profiling) expansions[b >> 4]++;
            call(defs[b >> 4], a);
            continue;
        }
        if (TAG(a) < TAG(b)) { port t = a; a = b; b = t; }
        u64 x = a >> 16, y = b >> 16;
        if (TAG(a) < CON) drop(a), drop(b);
        else if (TAG(b) >= CON) {
            if (KIND(a) == KIND(b) && (TAG(a) != DUP || identity[x >> 1] == identity[y >> 1])) {
                wire(mem[x], mem[y]);
                wire(mem[x + 1], mem[y + 1]);
            } else {
                if (profiling) {
                    profile_fan(a, b);
                    profile_fan(b, a);
                }
                u64 p = mk(), q = mk(), r = mk(), s = mk();
                mem[p] = r << 16, mem[r] = p << 16;
                mem[p + 1] = s << 16, mem[s] = (p + 1) << 16;
                mem[q] = (r + 1) << 16, mem[r + 1] = q << 16;
                mem[q + 1] = (s + 1) << 16, mem[s + 1] = (q + 1) << 16;
                wire(relocate_agent(b, p), mem[x]);
                wire(relocate_agent(b, q), mem[x + 1]);
                wire(relocate_agent(a, r), mem[y]);
                wire(relocate_agent(a, s), mem[y + 1]);
            }
            rm(x), rm(y);
        } else if (TAG(a) == OPR && ISVAL(b)) {
            u64 o = a >> 4 & 0x7FF;
            port c = mem[x];
            if (o == SWI) {
                u64 k = b >> 4 != 0, u = mk();
                mem[u + !k] = ERA;
                wire((u + k) << 16, mem[x + 1]);
                wire(CON | u << 16, mem[x]);
                rm(x);
            } else if (ISVAL(c)) {
                wire(a & FLIP << 4 ? op(o, c, b) : op(o, b, c), mem[x + 1]);
                rm(x);
            } else mem[x] = b, wire(a ^ FLIP << 4, c);
        } else {
            if (TAG(b) == BUF) BUFP(b)->rc++;
            wire(b, mem[x]);
            wire(b, mem[x + 1]);
            rm(x);
        }
    }
    sine_itrs += it;
    if (TAG(mem[root]) >= CON) {
        u64 node = mem[root] >> 16;
        links[node >> 1].a = 0;
        run(node);
        run(node + 1);
    }
}

void sine_load(const port *im) {
#ifdef SINE_FFI_RESET
    SINE_FFI_RESET();
#endif
    u64 nd = *im++, nb = *im++, mx = 0;
    if (sine_cap < 4 || sine_cap % 2) die("invalid heap size");
    prepare_demand(nd);
    buf **bf = malloc(nb * sizeof *bf);
    for (u64 i = 0; i < nb; i++) {
        u64 n = *im++;
        bf[i] = bnew(n), bf[i]->rc = 1ull << 62;
        memcpy(bf[i]->d, im, n), im += (n + 7) / 8;
    }
    defs = malloc(nd * sizeof *defs);
    for (u64 i = 0; i < nd; i++) {
        u64 n = 3 + 2 * (im[0] + im[1]);
        port *d = defs[i] = malloc(n * 8);
        if (im[0] > mx) mx = im[0];
        for (u64 j = 0; j < n; j++, im++)
            d[j] = j > 1 && TAG(*im) == BUF ? (port)bf[*im >> 4] | BUF : *im;
    }
    free(bf), free(mem), free(loc);
    mem = calloc(sine_cap, 8), loc = malloc(mx * 8);
    if (!mem || (mx && !loc)) die("heap allocation failed");
    top = 2, fl = na = 0;
}

port sine_run(void) {
    u64 n = mk();
    mem[n] = TOK, mem[n + 1] = 0, mem[0] = (n + 1) << 16;
    push(REF, CON | n << 16);
    run(0);
    report_demand();
    return mem[0];
}

void sine_show(FILE *f, port p) {
    u64 t = TAG(p), v = p >> 16;
    if (t == VAR) fprintf(f, "x%lld", (long long)(v < mem[v] >> 16 ? v : mem[v] >> 16));
    else if (t == ERA) fputc('*', f);
    else if (t == NUM) fprintf(f, "%lld", (long long)INT(p));
    else if (t == BUF) {
        buf *value = BUFP(p);
        fputc('"', f);
        fwrite(value->d, 1, value->len, f);
        fputc('"', f);
    }
    else if (t == TOK) fputc('!', f);
    else if (t == REF) fprintf(f, "@%lld", (long long)(p >> 4));
    else {
        fputc("({$"[t - CON], f), sine_show(f, mem[v]), fputc(' ', f);
        sine_show(f, mem[v + 1]), fputc(")})"[t - CON], f);
    }
}
