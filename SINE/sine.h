// SINE: an interaction-net runtime. port = val:48 | ext:12 | tag:4.
#ifndef SINE_H
#define SINE_H
#include <stdint.h>
#include <stdio.h>

typedef uint64_t port;

// VAR: an auxiliary slot. ERA..REF: nullary agents, payload in the upper 60 bits.
// CON, DUP, OPR: binary agents; val = node, ext = label (CON, DUP) or operator (OPR).
// A slot holds the port it is wired to: an agent's port (that agent's principal
// port) or the VAR of another slot, which then holds the VAR of this one.
enum { VAR, ERA, NUM, BUF, TOK, REF, FLOAT_RESULT, CON = 8, DUP, OPR };

// Operators: x arrives at the principal port, y at slot 0; the result goes to slot 1.
enum {
    ADD, SUB, MUL, DIV, REM, AND, OR, XOR, SHL, SHR, EQ, LT,    // 60-bit integers
    FADD, FSUB, FMUL, FDIV, FLT, ITOF, FTOI,    // doubles, low 4 bits cut
    LEN, GET, CAT, BYTE,                        // buffers
    SWI,    // slot 0 meets a pair of branches: x == 0 picks the first, else the second
    PUSH,   // token, value -> token: adds an argument for the next CALL
    CALL,   // token, function number -> (token, result): runs sine_ffi[y]
    FRESULT,
    FLIP = 0x800
};

// Image: ndefs nbufs buf* def*; def 0 is main and gets applied to the world token.
//   buf = len, bytes padded to 8
//   def = nnodes nredexes root slots[2 * nnodes] redexes[2 * nredexes]
// Node, def and buffer numbers in a def are local to the image:
#define SINE_VAR(n, s)    ((port)(2 * (n) + (s)) << 16)     // slot s (0 or 1) of node n
#define SINE_NOD(t, e, n) ((port)(n) << 17 | (port)(e) << 4 | (t))
#define SINE_NUM(v)       ((port)(v) << 4 | NUM)
#define SINE_REF(d)       ((port)(d) << 4 | REF)
#define SINE_BUF(i)       ((port)(i) << 4 | BUF)

typedef struct { _Atomic uint64_t rc; uint64_t len; unsigned char d[]; } buf;    // BUF payload: a Buf *

extern uint64_t sine_cap, sine_itrs;     // memory size in slots; interactions done
extern uint64_t sine_tasks;
extern port (*sine_ffi[64])(port *arg);  // foreign functions; they own their arguments
port sine_pair(port first, port second);
void sine_load(const port *image);
port sine_run(void);                     // normalises main, returns its result
void sine_show(FILE *f, port p);

#endif
