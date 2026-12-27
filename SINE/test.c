#include "sine.h"
#include <string.h>
#include <time.h>

#define V       SINE_VAR
#define C(n)    SINE_NOD(CON, 0, n)
#define D(n)    SINE_NOD(DUP, 0, n)
#define O(o, n) SINE_NOD(OPR, o, n)
#define I       SINE_NUM
#define R       SINE_REF
#define HELLO   6, 0x0a6f6c6c6568   // "hello\n"

// @0 = λw. (@1 n);  @1 = λn. (switch n {0: @2; _: @3} n);  @2 = λm. v
#define MAIN(n) 2, 1, C(0),  ERA, V(1, 1),  I(n), V(0, 1),  R(1), C(1)
#define F       5, 0, C(0),  D(1), V(4, 1),  O(SWI, 2), V(4, 0),  C(3), C(4), \
                R(2), R(3),  V(1, 1), V(0, 1)
#define K(v)    1, 0, C(0),  ERA, I(v)

static port arith[] = { 1, 0,       // λw. (2 + 3) * 7
    3, 1, C(0),
    ERA, V(2, 1),  I(3), O(MUL, 2),  I(7), V(0, 1),
    I(2), O(ADD, 1) };

static port copy[] = { 1, 0,        // λw. let f = λx. x in (f 1, f 2)
    6, 1, C(0),
    ERA, C(5),  V(1, 1), V(1, 0),  C(3), C(4),
    I(1), V(5, 0),  I(2), V(5, 1),  V(3, 1), V(4, 1),
    C(1), D(2) };

static port residual[] = { 1, 0,
    4, 1, C(0),
    ERA, C(3),  I(1), I(2),  V(3, 0), V(3, 1),  V(2, 0), V(2, 1),
    D(1), D(2) };

static port sum[] = { 4, 0, MAIN(1000000), F, K(0),     // @3 = λm. m + (@1 (m - 1))
    5, 1, C(0),
    D(1), V(3, 1),  O(SUB, 2), O(ADD, 3),  I(1), V(4, 0),  V(4, 1), V(0, 1),
    V(2, 1), V(3, 0),
    R(1), C(4) };

static port pow2[] = { 4, 0, MAIN(24), F, K(1),     // @3 = λm. (@1 (m-1)) + (@1 (m-1))
    6, 2, C(0),
    O(SUB, 1), V(3, 1),  I(1), D(2),  V(4, 0), V(5, 0),  V(5, 1), V(0, 1),
    V(2, 0), O(ADD, 3),  V(2, 1), V(3, 0),
    R(1), C(4),  R(1), C(5) };

static port bufs[] = { 1, 1, HELLO,     // λw. len (s ++ s)
    4, 1, C(0),
    ERA, V(3, 1),  O(CAT, 2), V(2, 0),  V(1, 1), O(LEN, 3),  I(0), V(0, 1),
    SINE_BUF(0), D(1) };

static port io[] = { 1, 1, HELLO,       // λw. write w 1 s
    4, 0, C(0),
    O(PUSH, 1), V(3, 1),  I(1), O(PUSH, 2),  SINE_BUF(0), O(CALL, 3),  I(0), V(0, 1) };

static int check(const char *name, const port *im, const char *want) {
    char *got;
    size_t n;
    FILE *f = open_memstream(&got, &n);
    sine_itrs = 0, sine_load(im);
    clock_t t = clock();
    sine_show(f, sine_run());
    double s = (double)(clock() - t) / CLOCKS_PER_SEC;
    fclose(f);
    int bad = strcmp(got, want) != 0;
    printf("%-5s %-4s %s  (%llu interactions, %.2f s)\n", name, bad ? "FAIL" : "ok", got,
           (long long)sine_itrs, s);
    return bad;
}

int main(void) {
    return check("arith", arith, "35") + check("copy", copy, "(1 2)")
        + check("residual", residual, "(1 2)")
        + check("sum", sum, "500000500000") + check("pow2", pow2, "16777216")
        + check("bufs", bufs, "12") + check("io", io, "(! 6)");
}
