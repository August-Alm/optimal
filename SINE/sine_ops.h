#ifndef SINE_OPS_H
#define SINE_OPS_H

#include "sine.h"
#include <stdlib.h>

typedef uint64_t u64;
typedef int64_t i64;

#define TAG(p)   ((p) & 15)
#define INT(p)   ((i64)(p) >> 4)
#define NUMP(v)  SINE_NUM(v)
#define BUFP(p)  ((buf *)((p) & ~15ull))

static inline buf *bnew(u64 size) {
    buf *buffer = (buf *)malloc(sizeof *buffer + size + 1);
    buffer->rc = 1;
    buffer->len = size;
    buffer->d[size] = 0;
    return buffer;
}

static inline void drop(port value) {
    if (TAG(value) == BUF && !--BUFP(value)->rc) free(BUFP(value));
}

#endif