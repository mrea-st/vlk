// A small M-profile image. The vector table at the start of flash is the only
// reference to the exception handlers, the code before each handler ends in a
// call that does not return, and some functions are reached only by tail
// calls from functions after them.

typedef unsigned int u32;

extern u32 stack_top[];
volatile u32 ticks;
volatile u32 received;
volatile u32 state;

__attribute__((noinline, noreturn)) void halt(void) {
    for (;;) {
        state = 0xdead;
    }
}

__attribute__((noinline)) void notify(u32 flags) {
    state |= flags;
}

__attribute__((noinline)) void receive(u32 byte) {
    received = byte;
    notify(4);
}

__attribute__((noinline)) void enable_irq(u32 irq, u32 priority) {
    ((volatile unsigned char *)0xe000e400)[irq] = (unsigned char)(priority << 4);
    ((volatile u32 *)0xe000e100)[irq >> 5] = 1u << (irq & 31);
}

__attribute__((noinline)) void timer_init(void) {
    enable_irq(28, 7);
}

__attribute__((noinline)) void serial_init(void) {
    enable_irq(38, 12);
}

__attribute__((noinline)) u32 command(u32 code) {
    switch (code) {
    case 0: return ticks;
    case 1: return received;
    case 2: return state;
    case 3: ticks = 0; return 1;
    case 4: received = 0; return 2;
    case 5: state = 0; return 3;
    case 6: return ticks + received;
    case 7: return ticks ^ state;
    default: return 0;
    }
}

__attribute__((noinline)) void fail(void) {
    halt();
}

void fault_handler(void) {
    state = 0xfa17;
    halt();
}

void timer_handler(void) {
    ticks = ticks + 1;
}

void serial_handler(void) {
    receive(ticks);
    halt();
}

void systick_handler(void) {
    ticks = ticks + command(ticks & 7);
}

int main(void) {
    timer_init();
    serial_init();
    for (;;) {
        if (command(received) == 0) {
            fail();
        }
    }
}

void reset_handler(void) {
    main();
    halt();
}

typedef void (*handler)(void);

__attribute__((section(".vectors"), used)) const handler vectors[48] = {
    (handler)stack_top,
    reset_handler,
    fault_handler,
    fault_handler,
    [11] = systick_handler,
    [15] = systick_handler,
    [16 + 28] = timer_handler,
    [16 + 31] = serial_handler,
};
