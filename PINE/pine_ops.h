#ifndef PINE_OPS_H
#define PINE_OPS_H

#include "pine.h"
#include <stdatomic.h>
#include <stdlib.h>

typedef uint64_t u64;
typedef int64_t i64;

#define RAW(p)   ((p) & 15)
static inline u64 TAG(port value) {
    u64 tag = RAW(value);
    return tag <= OPR ? tag : tag == SUP ? DUP : CON;
}
#define INT(p)   ((i64)(p) >> 4)
#define NUMP(v)  PINE_NUM(v)
#define BUFP(p)  ((buf *)((p) & ~15ull))

static inline buf *bnew(u64 size) {
    buf *buffer = (buf *)malloc(sizeof *buffer + size + 1);
    atomic_init(&buffer->rc, 1);
    buffer->len = size;
    buffer->d[size] = 0;
    return buffer;
}

static inline void retain(buf *buffer) {
    if (atomic_load_explicit(&buffer->rc, memory_order_relaxed) != UINT64_MAX)
        atomic_fetch_add_explicit(&buffer->rc, 1, memory_order_relaxed);
}

static inline void drop(port value) {
    if (TAG(value) != BUF) return;
    buf *buffer = BUFP(value);
    if (atomic_load_explicit(&buffer->rc, memory_order_relaxed) != UINT64_MAX &&
        atomic_fetch_sub_explicit(&buffer->rc, 1, memory_order_acq_rel) == 1) free(buffer);
}

#endif