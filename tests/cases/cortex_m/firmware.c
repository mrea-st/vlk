// A small M-profile image. The vector table at the start of flash is the only
// reference to the exception handlers, the code before each handler ends in a
// call that does not return, and some functions are reached only by tail
// calls from functions after them or from the function just before. One
// handler ends in a call of the function right after it, one function is
// reached only through a table of pointers and follows a call that does not
// return, a switch jumps through a table of halfwords, and the linker places
// constant tables, whose words read as returns, among the code.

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

void store_scaled(u32 value);

__attribute__((noinline)) void scale(u32 value) {
    notify(value);
    store_scaled(value + 1);
}

__attribute__((noinline)) void store_scaled(u32 value) {
    state = value * 3;
}

__attribute__((noreturn)) void spin(void);

void default_handler(void) {
    spin();
}

__attribute__((noinline, noreturn)) void spin(void) {
    for (;;) {
        state = 0x5911;
    }
}

__attribute__((noinline, noreturn)) void reboot(void) {
    *(volatile u32 *)0xe000ed0c = 0x05fa0004;
    halt();
}

__attribute__((noinline)) void on_event(void) {
    state = state ^ 0x1234;
}

typedef void (*callback)(void);

const callback callbacks[2] = {on_event, timer_init};

// Words that read as `bx lr` and `pop {r4, pc}`.
const u32 gains[8] = {0x47704770, 0x0000bd10, 0x47700001, 0xbd104770,
                      0x00020003, 0x4770bd10, 0x00000004, 0xbd100005};

__attribute__((noinline)) u32 gain(u32 index) {
    return gains[index & 7];
}

__attribute__((noinline)) u32 report(u32 code) {
    switch (code) {
    case 0: notify(1); notify(2); notify(3); notify(4); return gain(code) + ticks;
    case 1: notify(5); notify(6); notify(7); notify(8); return gain(code) ^ received;
    case 2: notify(9); notify(10); notify(11); notify(12); return gain(code) - state;
    case 3: notify(13); notify(14); notify(15); notify(16); return gain(code) * ticks;
    case 4: notify(17); notify(18); notify(19); notify(20); return gain(code) + received;
    case 5: notify(21); notify(22); notify(23); notify(24); return gain(code) | state;
    case 6: notify(25); notify(26); notify(27); notify(28); return gain(code) & ticks;
    case 7: notify(29); notify(30); notify(31); notify(32); return gain(code) << 1;
    case 8: notify(33); notify(34); notify(35); notify(36); return gain(code) >> 1;
    case 9: notify(37); notify(38); notify(39); notify(40); return gain(code) + 9;
    case 10: notify(41); notify(42); notify(43); notify(44); return gain(code) ^ 10;
    case 11: notify(45); notify(46); notify(47); notify(48); return gain(code) - 11;
    case 12: notify(49); notify(50); notify(51); notify(52); return gain(code) * 12;
    case 13: notify(53); notify(54); notify(55); notify(56); return gain(code) + ticks + 13;
    case 14: notify(57); notify(58); notify(59); notify(60); return gain(code) + received + 14;
    case 15: notify(61); notify(62); notify(63); notify(64); return gain(code) + state + 15;
    default: return 0;
    }
}

int main(void) {
    timer_init();
    serial_init();
    scale(received);
    for (;;) {
        callbacks[ticks & 1]();
        if (command(received) == 0 || report(received & 15) == 0) {
            fail();
        }
        if (state == 0) {
            reboot();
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
    [14] = default_handler,
    [16 + 28] = timer_handler,
    [16 + 31] = serial_handler,
};
