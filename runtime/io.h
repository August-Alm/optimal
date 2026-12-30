#ifndef OPTIMAL_IO_H
#define OPTIMAL_IO_H

#include "../PINE/pine_ops.h"
#include <errno.h>
#include <fcntl.h>
#include <string.h>
#include <unistd.h>

enum { IO_SLOTS = 256, IO_EOF = -1, IO_MAX_READ = 1 << 20 };
typedef struct { i64 id; int fd, mode; } io_handle;
static io_handle handles[IO_SLOTS];

static inline port io_result(int code, port value) {
    return pine_pair(NUMP(-code), value);
}

static inline void reset_handles(void) {
    for (int slot = 3; slot < IO_SLOTS; slot++) {
        if (handles[slot].id && handles[slot].fd >= 0) close(handles[slot].fd);
        handles[slot] = (io_handle){0, -1, 0};
    }
}

static inline int descriptor(port value) {
    i64 id = INT(value);
    if (id < 0) return -1;
    if (id < 3) return (int)id;
    io_handle entry = handles[id % IO_SLOTS];
    return entry.id == id ? entry.fd : -1;
}

static inline int check_access(port value, int fd, int writing) {
    if (fd < 0) return EBADF;
    i64 id = INT(value);
    int mode = id < 3 ? id != 0 : handles[id % IO_SLOTS].mode;
    if (writing ? mode == 0 : mode == 1 || mode == 2) return EINVAL;
    return 0;
}

static inline port handle_open(port *args) {
    static const int flags[] = {O_RDONLY, O_WRONLY | O_CREAT | O_TRUNC,
        O_WRONLY | O_CREAT | O_APPEND, O_RDWR | O_CREAT};
    buf *path = BUFP(args[0]);
    i64 mode = INT(args[1]), id = 0;
    int code = EINVAL;
    if (mode >= 0 && mode < 4 && !memchr(path->d, 0, path->len)) {
        int slot = 3;
        while (slot < IO_SLOTS && handles[slot].fd >= 0) slot++;
        code = EMFILE;
        if (slot < IO_SLOTS) {
            char *name = strndup((const char *)path->d, path->len);
            int fd = name ? open(name, flags[mode] | O_CLOEXEC, 0666) : -1;
            code = fd < 0 ? errno : 0;
            free(name);
            if (fd >= 0) {
                id = handles[slot].id ? handles[slot].id + IO_SLOTS : slot;
                handles[slot] = (io_handle){id, fd, (int)mode};
            }
        }
    }
    drop(args[0]);
    return io_result(code, NUMP(id));
}

static inline port handle_close(port *args) {
    int fd = descriptor(args[0]);
    int code = fd < 0 ? EBADF : EINVAL;
    if (fd >= 0 && INT(args[0]) >= 3) {
        handles[INT(args[0]) % IO_SLOTS].fd = -1;
        code = close(fd) < 0 ? errno : 0;
    }
    return io_result(code, NUMP(0));
}

static inline port handle_flush(port *args) {
    return io_result(descriptor(args[0]) < 0 ? EBADF : 0, NUMP(0));
}

static inline port handle_write(port *args) {
    int fd = descriptor(args[0]);
    int code = check_access(args[0], fd, 1);
    buf *bytes = BUFP(args[1]);
    u64 offset = 0;
    while (!code && offset < bytes->len) {
        ssize_t count = write(fd, bytes->d + offset, bytes->len - offset);
        if (count > 0) offset += count;
        else if (!count || errno != EINTR) code = count ? errno : EIO;
    }
    drop(args[1]);
    return io_result(code, NUMP(offset));
}

static inline port handle_read(port *args) {
    int fd = descriptor(args[0]);
    i64 size = INT(args[1]);
    int code = check_access(args[0], fd, 0);
    if (!code && (size < 0 || size > IO_MAX_READ)) code = EINVAL;
    buf *bytes = bnew(code ? 0 : size);
    if (!code) {
        ssize_t count;
        do count = read(fd, bytes->d, size); while (count < 0 && errno == EINTR);
        if (count < 0) code = errno;
        bytes->len = count < 0 ? 0 : (u64)count;
        bytes->d[bytes->len] = 0;
    }
    return io_result(code, (port)bytes | BUF);
}

static inline port handle_collect(port *args) {
    int fd = descriptor(args[0]), line = INT(args[1]);
    int code = check_access(args[0], fd, 0);
    size_t capacity = 4096, used = 0;
    buf *bytes = bnew(capacity);
    while (!code) {
        if (used == capacity) {
            if (capacity > (SIZE_MAX - sizeof(buf) - 1) / 2) { code = ENOMEM; break; }
            capacity *= 2;
            buf *grown = (buf *)realloc(bytes, sizeof(buf) + capacity + 1);
            if (!grown) { code = ENOMEM; break; }
            bytes = grown;
        }
        ssize_t count = read(fd, bytes->d + used, line ? 1 : capacity - used);
        if (count < 0 && errno == EINTR) continue;
        if (count <= 0) {
            code = count < 0 ? errno : line && !used ? IO_EOF : 0;
            break;
        }
        if (line && bytes->d[used] == '\n') break;
        used += count;
    }
    bytes->len = used;
    bytes->d[used] = 0;
    return io_result(code, (port)bytes | BUF);
}

static inline port error_info(port *args) {
    int code = -INT(args[0]), kind;
    switch (code) {
    case ENOENT: kind = 0; break;
    case EEXIST: kind = 1; break;
    case EACCES: case EPERM: kind = 2; break;
    case EINVAL: case EISDIR: case ENOTDIR: kind = 3; break;
    case EBUSY: kind = 4; break;
    case ENOMEM: case EMFILE: case ENFILE: case ENOSPC: kind = 5; break;
    case EBADF: kind = 6; break;
    case IO_EOF: kind = 7; break;
    default: kind = 8;
    }
    const char *message = code == IO_EOF ? "End of file" : strerror(code);
    buf *text = bnew(strlen(message));
    memcpy(text->d, message, text->len);
    return pine_pair(NUMP(kind), (port)text | BUF);
}

static inline port unhandled_error(port *args) {
    buf *message = BUFP(args[0]);
    fwrite(message->d, 1, message->len, stderr);
    fputc('\n', stderr);
    drop(args[0]);
    exit(1);
}

static inline port get_args(port *args) {
    (void)args;
    size_t size = 0;
    for (int index = 0; index < program_argc; index++)
        size += strlen(program_argv[index]) + 1;
    buf *bytes = bnew(size);
    size_t offset = 0;
    for (int index = 0; index < program_argc; index++) {
        size_t length = strlen(program_argv[index]) + 1;
        memcpy(bytes->d + offset, program_argv[index], length);
        offset += length;
    }
    return io_result(0, (port)bytes | BUF);
}

#define PINE_FFI_RESET reset_handles
#define PINE_FFI_ENTRIES [5] = handle_open, handle_close, handle_flush, handle_read, \
    handle_write, handle_collect, error_info, unhandled_error, get_args,

#endif