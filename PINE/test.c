#include "pine_ops.h"
#include <string.h>
#include <time.h>

#define V       PINE_VAR
#define C(n)    PINE_NOD(LAM, 0, n)
#define A(n)    PINE_NOD(APP, 0, n)
#define P(n)    PINE_NOD(PAIR, 0, n)
#define D(n)    PINE_NOD(DUP, 0, n)
#define O(o, n) PINE_NOD(OPR, o, n)
#define I       PINE_NUM
#define R       PINE_REF
#define HELLO   6, 0x0a6f6c6c6568   // "hello\n"

// @0 = λw. (@1 n);  @1 = λn. (switch n {0: @2; _: @3} n);  @2 = λm. v
#define MAIN(n) 2, 1, C(0),  ERA, V(1, 1),  I(n), V(0, 1),  R(1), A(1)
#define F       5, 0, C(0),  D(1), V(4, 1),  O(SWI, 2), V(4, 0),  P(3), A(4), \
                R(2), R(3),  V(1, 1), V(0, 1)
#define K(v)    1, 0, C(0),  ERA, I(v)

static port arith[] = { 1, 0,       // λw. (2 + 3) * 7
    3, 1, C(0),
    ERA, V(2, 1),  I(3), O(MUL, 2),  I(7), V(0, 1),
    I(2), O(ADD, 1) };

static port saturated[] = { 2, 0,
    4, 1, C(0), ERA, V(3, 1), ERA, A(2), I(49), A(3), I(7), V(0, 1), R(1), A(1),
    4, 0, C(1), V(3, 0), V(3, 1), ERA, C(2), O(SUB, 3), C(0), V(0, 0), V(0, 1) };

static port packed[] = { 3, 0,
    3, 1, C(0), ERA, V(2, 1), ERA, A(2), I(7), V(0, 1), R(1), A(1),
    6, 1, C(0), ERA, C(1), V(3, 0), V(5, 1), ERA, A(4), V(1, 0), A(5),
    I(50), A(3), I(1), V(1, 1), R(2), A(2),
    6, 0, C(0), ERA, C(1), O(SUB, 4), C(2), V(4, 0), C(3), V(5, 0), V(5, 1),
    V(2, 0), O(SUB, 5), V(3, 0), V(3, 1) };

static port matching[] = { 1, 0,
    6, 1, C(0), ERA, V(1, 1), P(2), V(0, 1), ERA, C(3),
    PINE_NOD(SELECT, 0, 4), V(4, 1), ERA, V(3, 1), I(7), I(42),
    PINE_NOD(CASE, 2, 1), PINE_NOD(PAIR, 2, 5) };

static port copy[] = { 1, 0,        // λw. let f = λx. x in (f 1, f 2)
    6, 1, C(0),
    ERA, P(5),  V(1, 1), V(1, 0),  A(3), A(4),
    I(1), V(5, 0),  I(2), V(5, 1),  V(3, 1), V(4, 1),
    C(1), D(2) };

static port residual[] = { 1, 0,
    4, 1, C(0),
    ERA, P(3),  I(1), I(2),  V(3, 0), V(3, 1),  V(2, 0), V(2, 1),
    PINE_NOD(SUP, 0, 1), D(2) };

static port sum[] = { 4, 0, MAIN(1000000), F, K(0),     // @3 = λm. m + (@1 (m - 1))
    5, 1, C(0),
    D(1), V(3, 1),  O(SUB, 2), O(ADD, 3),  I(1), V(4, 0),  V(4, 1), V(0, 1),
    V(2, 1), V(3, 0),
    R(1), A(4) };

#define TREE(op) O(SUB, 1), V(3, 1),  I(1), D(2),  V(4, 0), V(5, 0),  V(5, 1), V(0, 1), \
                 V(2, 0), O(op, 3),  V(2, 1), V(3, 0)
#define BRANCHES R(1), A(4),  R(1), A(5)

static port pow2[] = { 4, 0, MAIN(24), F, K(1), 6, 2, C(0), TREE(ADD), BRANCHES };

static port indirect[] = { 4, 0,
    6, 1, C(0), ERA, V(5, 1), I(12), D(2), O(MUL, 3), O(MUL, 4),
    I(2), O(ADD, 5), I(3), V(5, 0), V(4, 1), V(0, 1), R(1), A(1),
    F, K(1), 6, 2, C(0), TREE(ADD), BRANCHES };

static port nested_adds[] = { 2, 0,
    6, 3, C(0), ERA, V(1, 1), V(5, 1), V(0, 1), V(4, 1), O(ADD, 1),
    I(0), O(ADD, 2), I(0), V(2, 0), I(2), V(1, 0),
    R(1), A(3), R(1), A(4), I(1), O(MUL, 5), K(20) };

static port strings[] = { 4, 1, HELLO,
    3, 1, C(0), ERA, V(2, 1), I(12), O(LEN, 2), I(0), V(0, 1), R(1), A(1),
    F, 1, 0, C(0), ERA, PINE_BUF(0),
    7, 3, C(0), TREE(CAT), ERA, PINE_BUF(0), BRANCHES, ERA, C(6) };

static port bufs[] = { 1, 1, HELLO,     // λw. len (s ++ s)
    4, 1, C(0),
    ERA, V(3, 1),  O(CAT, 2), V(2, 0),  V(1, 1), O(LEN, 3),  I(0), V(0, 1),
    PINE_BUF(0), D(1) };

static port io[] = { 1, 1, HELLO,       // λw. write w 1 s
    4, 0, C(0),
    O(PUSH, 1), V(3, 1),  I(1), O(PUSH, 2),  PINE_BUF(0), O(CALL, 3),  I(0), V(0, 1) };

static port nested[] = { 2, 0,
    2, 0, C(0), O(CALL, 1), V(1, 1), I(63), V(0, 1),
    0, 0, I(42) };

static buf *shared;

static port make_nested(port *args) {
    (void)args;
    shared = bnew(1);
    shared->d[0] = 'x';
    port value = (port)shared | BUF;
    for (unsigned index = 0; index < 40; index++) {
        shared->rc++;
        pine_pair(value, ERA);
    }
    return pine_pair(R(1), pine_pair(value, I(7)));
}

static int check(const char *name, const port *im, const char *want) {
    char *got;
    size_t n;
    FILE *f = open_memstream(&got, &n);
    pine_itrs = 0, pine_load(im);
    struct timespec start, finish;
    clock_gettime(CLOCK_MONOTONIC, &start);
    pine_show(f, pine_run());
    clock_gettime(CLOCK_MONOTONIC, &finish);
    double s = finish.tv_sec - start.tv_sec + (finish.tv_nsec - start.tv_nsec) / 1e9;
    fclose(f);
    int bad = strcmp(got, want) != 0;
    printf("%-5s %-4s %s  (%llu interactions, %.2f s)\n", name, bad ? "FAIL" : "ok", got,
           (long long)pine_itrs, s);
    free(got);
    return bad;
}

static int check_jobs(const char *name, port hint, port token, u64 expected) {
    port image[] = { 4, 0,
        3, 1, C(0), ERA, V(2, 1), ERA, A(2), I(1), V(0, 1), R(1), A(1),
        12, 3, C(0), ERA, C(1), V(11, 0), V(11, 1),
        ERA, A(3), I(20), A(4), I(0), V(9, 0),
        ERA, A(6), I(21), A(7), I(0), V(10, 0),
        ERA, A(9), V(4, 1), A(10), V(7, 1), A(11), V(1, 0), V(1, 1),
        R(2), A(2), R(2), A(5), R(3), A(8),
        4, 1, C(0), ERA, C(1), O(ADD, 3), C(2), V(3, 0), V(3, 1), V(2, 0), V(2, 1),
        token, ERA,
        6, 0, C(0), hint, C(1), O(ADD, 4), C(2), V(4, 0), C(3), V(5, 0), V(5, 1),
        V(2, 0), O(ADD, 5), V(3, 0), V(3, 1) };
    int failed = check(name, image, "42");
    if (pine_tasks == expected) return failed;
    fprintf(stderr, "%s dispatched %llu tasks, expected %llu\n", name,
            (unsigned long long)pine_tasks, (unsigned long long)expected);
    return 1;
}

int main(void) {
    pine_cap = 128;
    pine_ffi[63] = make_nested;
    int failed = check("case", matching, "42");
    failed += check("entry", saturated, "42");
    if (pine_itrs != 7) failed++;
    failed += check("pack", packed, "42");
    if (pine_itrs != 12) failed++;
    failed += check("gc", nested, "(! (42 (\"x\" 7)))");
    if (shared->rc != 1) {
        fprintf(stderr, "gc: expected one surviving buffer reference\n");
        failed++;
    }
    shared->rc++;
    pine_cap = 1ull << 28;
    failed += check("arith", arith, "35");
    if (shared->rc != 1) {
        fprintf(stderr, "gc: image reload retained a buffer reference\n");
        failed++;
    }
    drop((port)shared | BUF);
    failed += check("copy", copy, "(1 2)")
        + check("residual", residual, "(1 2)")
        + check("sum", sum, "500000500000") + check("pow2", pow2, "16777216")
        + check("bufs", bufs, "12") + check("io", io, "(! 6)");
    pine_cap = 256;
    setenv("PINE_WORKERS", "1", 1);
    failed += check("shared", indirect, "20480");
    uint64_t serial = pine_itrs;
    setenv("PINE_WORKERS", "4", 1);
    failed += check("shared", indirect, "20480");
    if (pine_tasks != 3 || pine_itrs > serial) {
        fprintf(stderr, "parallel reduction did not split the tree or repeated shared work\n");
        failed++;
    }
    failed += check("strings", strings, "24576");
    if (pine_tasks != 3) {
        fprintf(stderr, "parallel string reduction did not split the tree\n");
        failed++;
    }
    pine_cap = 16384;
    setenv("PINE_TEST_POOL", "private", 1);
    failed += check_jobs("strict", ERA | 16, I(0), 1);
    failed += check_jobs("private token", ERA | 16, TOK, 0);
    setenv("PINE_TEST_POOL", "shared", 1);
    failed += check_jobs("packed jobs", ERA, I(0), 1);
    failed += check_jobs("shared token", ERA, TOK, 0);
    failed += check("sites", nested_adds, "42");
    if (pine_tasks != 1) {
        fprintf(stderr, "failed outer addition suppressed the inner split\n");
        failed++;
    }
    return failed;
}
