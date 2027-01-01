CFLAGS = -O3 -std=gnu11 -Wall -Wextra -pthread
EXTENSIONS ?= ../runtime/operators.h ../runtime/operators.def ../runtime/io.h
ifneq ($(EXTENSIONS),)
CPPFLAGS += -I$(dir $(firstword $(EXTENSIONS))) -DPINE_EXTENSIONS='"$(notdir $(firstword $(EXTENSIONS)))"'
endif

all: pine test

pine: main.c pine.c pine.h pine_ops.h modal.h scheduler.h parallel.h shared.h $(EXTENSIONS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ main.c pine.c -lm

test: test.c pine.c pine.h pine_ops.h modal.h scheduler.h parallel.h shared.h $(EXTENSIONS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DPINE_TEST_POOLS -o $@ test.c pine.c -lm

.PHONY: check-modal
check-modal:
	@binary=$$(mktemp) && trap 'rm -f "$$binary"' EXIT && \
	  $(CC) $(CPPFLAGS) $(CFLAGS) -o "$$binary" test_modal.c -lm && "$$binary"

clean:
	rm -f pine test
