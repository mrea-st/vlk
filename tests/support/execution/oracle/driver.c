/* Runs one printed function on the inputs of each trial, as the IR
   interpreter runs the lifted function: memory nothing wrote holds the
   image's data, or else the trial's hash; each call to anything outside the
   function faults where nothing is mapped, is recorded, and returns the
   values the interpreter gives a call of that ordinal.

   The host header before this file supplies vlk_context, its register
   access and the addresses the host keeps for itself; the function's translation unit supplies vlk_entry, the callees
   and the keys of the result registers. */

#include <dlfcn.h>
#include <fcntl.h>
#include <inttypes.h>
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/time.h>
#include <unistd.h>

struct vlk_callee {
    uint64_t address;
    /* The integer arguments it reads as strings, one bit each. */
    uint32_t strings;
    /* 1 where it returns a structure at the address its first argument is,
       which it returns too; 4 or 8, the bytes of the float it returns on the
       x87 stack. */
    uint32_t result;
};
extern unsigned long long (*const vlk_entries[])(const unsigned long long *arguments);
extern const struct vlk_callee vlk_callees[];
extern const unsigned vlk_callee_count;
/* The interpreter's keys for the first two integer and float result
   registers of the binary's convention. */
extern const uint64_t vlk_result_keys[4];

#define VLK_PAGES 4096
#define VLK_CALLS 1024
#define VLK_STRING 256
#define VLK_WORDS 256
#define VLK_OUTPUT (1 << 22)
#define VLK_SPANS 4096
/* The words of the stack a call is recorded with. */
#ifndef VLK_STACK
#define VLK_STACK 8
#endif
/* The stack a run finds filled, and the one its faults are handled on. */
#define VLK_FILLED (1 << 16)
#define VLK_HANDLER (1 << 18)
/* How often the driver starts again for a layout that leaves the binary's
   addresses free. */
#define VLK_STARTS 16

struct vlk_range {
    uint64_t start, size, read_only;
    const uint8_t *bytes;
};

static struct vlk_range *vlk_ranges;
static uint64_t vlk_range_count;
/* The functions and imports of the binary, where a call must fault. */
static uint64_t *vlk_code;
static uint64_t vlk_code_count;

struct vlk_span {
    uintptr_t start, end;
};
/* The binary's pages this program keeps free of anything else, and those
   something of its own or of the system already holds. */
static struct vlk_span vlk_reserved[VLK_SPANS], vlk_occupied[VLK_SPANS];
static int vlk_reserved_count, vlk_occupied_count;
static long vlk_page_size;
static uintptr_t vlk_pages[VLK_PAGES];
static int vlk_page_count;
static uint64_t vlk_seed;
static uint64_t vlk_ordinal;
static sigjmp_buf vlk_jump;
/* Why the run stopped, when not by returning. */
static const char *volatile vlk_stop;
static volatile uint64_t vlk_stop_address;
static void *vlk_program_base;
static char vlk_output[VLK_OUTPUT];
static size_t vlk_length;
/* Whether the records of this run outgrew vlk_output. */
static int vlk_overflow;
/* Where the records go: the standard output the driver was given, which
   the code it runs cannot write to. */
static int vlk_records;

static uint64_t vlk_hash(uint64_t seed, uint64_t key) {
    uint64_t value = seed ^ (key * 0x9e3779b97f4a7c15ULL);
    value = (value ^ (value >> 30)) * 0xbf58476d1ce4e5b9ULL;
    value = (value ^ (value >> 27)) * 0x94d049bb133111ebULL;
    return value ^ (value >> 31);
}

static void vlk_text(const char *text) {
    while (*text) {
        if (vlk_length == VLK_OUTPUT) {
            vlk_overflow = 1;
            return;
        }
        vlk_output[vlk_length++] = *text++;
    }
}

/* Sends the records of one run as a frame: its length, then the records. */
static void vlk_send(void) {
    char header[32];
    int length = snprintf(header, sizeof header, "= %zx\n", vlk_length);
    const char *parts[2] = {header, vlk_output};
    size_t sizes[2] = {(size_t)length, vlk_length};
    for (int i = 0; i < 2; i++) {
        size_t sent = 0;
        while (sent < sizes[i]) {
            ssize_t wrote = write(vlk_records, parts[i] + sent, sizes[i] - sent);
            if (wrote <= 0) {
                exit(2);
            }
            sent += (size_t)wrote;
        }
    }
}

static void vlk_hex(uint64_t value) {
    char digits[17];
    int at = 16;
    digits[at] = 0;
    do {
        digits[--at] = "0123456789abcdef"[value & 15];
        value >>= 4;
    } while (value);
    vlk_text(" ");
    vlk_text(digits + at);
}

static void vlk_byte(uint8_t value) {
    char digits[3] = {"0123456789abcdef"[value >> 4], "0123456789abcdef"[value & 15], 0};
    vlk_text(digits);
}

static const struct vlk_range *vlk_range_at(uint64_t address) {
    uint64_t low = 0, high = vlk_range_count;
    while (low < high) {
        uint64_t middle = (low + high) / 2;
        if (vlk_ranges[middle].start + vlk_ranges[middle].size <= address) {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    if (low < vlk_range_count && vlk_ranges[low].start <= address) {
        return &vlk_ranges[low];
    }
    return 0;
}

/* What the interpreter reads at an address nothing wrote. */
static uint8_t vlk_initial(uint64_t address) {
    const struct vlk_range *range = vlk_range_at(address);
    if (range) {
        return range->bytes[address - range->start];
    }
    if (vlk_seed >> 63) {
        uint64_t word = 0x300000000000ULL + (vlk_hash(vlk_seed, address & ~7ULL) & 0xfff8);
        return (uint8_t)(word >> (address % 8 * 8));
    }
    return (uint8_t)vlk_hash(vlk_seed, address);
}

/* Whether something is mapped at `address` that a read would not fault on. */
static int vlk_readable(uintptr_t address) {
    int ends[2];
    if (pipe(ends) != 0) {
        exit(2);
    }
    int readable = write(ends[1], (const void *)address, 1) == 1;
    close(ends[0]);
    close(ends[1]);
    return readable;
}

static int vlk_in(const struct vlk_span *spans, int count, uintptr_t page) {
    for (int i = 0; i < count; i++) {
        if (spans[i].start <= page && page < spans[i].end) {
            return 1;
        }
    }
    return 0;
}

static void vlk_add(struct vlk_span *spans, int *count, uintptr_t start, uintptr_t end) {
    if (*count > 0 && spans[*count - 1].end == start) {
        spans[*count - 1].end = end;
        return;
    }
    if (*count == VLK_SPANS) {
        exit(2);
    }
    spans[(*count)++] = (struct vlk_span){start, end};
}

/* Takes the pages from `start` to `end` so that nothing else is mapped
   there and every access faults, and notes those already taken. Pages the
   system gives to no program are neither: an access to them faults too. */
static void vlk_reserve(uintptr_t start, uintptr_t end) {
    void *mapped = mmap((void *)start, end - start, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (mapped == (void *)start) {
        vlk_add(vlk_reserved, &vlk_reserved_count, start, end);
        return;
    }
    if (mapped != MAP_FAILED) {
        munmap(mapped, end - start);
    }
    uintptr_t pages = (end - start) / vlk_page_size;
    if (pages > 1) {
        uintptr_t middle = start + pages / 2 * vlk_page_size;
        vlk_reserve(start, middle);
        vlk_reserve(middle, end);
    } else if (!vlk_in(vlk_reserved, vlk_reserved_count, start) && vlk_readable(start)) {
        vlk_add(vlk_occupied, &vlk_occupied_count, start, end);
    }
}

static void vlk_reserve_binary(void) {
    uintptr_t mask = ~(uintptr_t)(vlk_page_size - 1);
    for (uint64_t i = 0; i < vlk_range_count; i++) {
        uintptr_t start = vlk_ranges[i].start & mask;
        uintptr_t end = (vlk_ranges[i].start + vlk_ranges[i].size + vlk_page_size - 1) & mask;
        if (start < end) {
            vlk_reserve(start, end);
        }
    }
    uintptr_t last = 1;
    for (uint64_t i = 0; i < vlk_code_count; i++) {
        uintptr_t page = vlk_code[i] & mask;
        if (page != last && !vlk_in(vlk_occupied, vlk_occupied_count, page)) {
            vlk_reserve(page, page + vlk_page_size);
        }
        last = page;
    }
}

static int vlk_mapped(uintptr_t page) {
    for (int i = 0; i < vlk_page_count; i++) {
        if (vlk_pages[i] == page) {
            return 1;
        }
    }
    return 0;
}

/* Whether the page holds image data, and whether all of it is read-only. */
static int vlk_image_page(uintptr_t page, int *read_only) {
    int found = 0;
    *read_only = 1;
    for (uint64_t i = 0; i < vlk_range_count; i++) {
        const struct vlk_range *range = &vlk_ranges[i];
        if (range->start < page + vlk_page_size && page < range->start + range->size) {
            found = 1;
            *read_only &= range->read_only != 0;
        }
    }
    return found;
}

/* Prints the bytes a value points to when it points into this program, as
   a string literal or a constant table of the printed code does: they stand
   for the image's constant data at the address the interpreter has. */
static void vlk_pointee(const char *tag, uint64_t place, uint64_t value) {
    Dl_info info;
    if (value == 0 || !dladdr((const void *)(uintptr_t)value, &info) ||
        info.dli_fbase != vlk_program_base || !vlk_readable((uintptr_t)value)) {
        return;
    }
    vlk_text(tag);
    vlk_hex(place);
    vlk_text(" ");
    for (int at = 0; at < 64; at++) {
        if ((value + at) % vlk_page_size == 0 && !vlk_readable((uintptr_t)value + at)) {
            break;
        }
        uint8_t byte = ((const volatile uint8_t *)(uintptr_t)value)[at];
        vlk_byte(byte);
        if (byte == 0) {
            break;
        }
    }
    vlk_text("\n");
}

static void vlk_finish(const char *stop, uint64_t address) {
    /* A record the stop interrupts is dropped whole. */
    while (vlk_length > 0 && vlk_output[vlk_length - 1] != '\n') {
        vlk_length--;
    }
    vlk_stop = stop;
    vlk_stop_address = address;
    siglongjmp(vlk_jump, 1);
}

static struct vlk_callee vlk_callee_at(uint64_t target) {
    for (unsigned i = 0; i < vlk_callee_count; i++) {
        if (vlk_callees[i].address == target) {
            return vlk_callees[i];
        }
    }
    return (struct vlk_callee){0};
}

/* The callees this run ends at, as functions that do not return. */
static uint64_t vlk_ends[16];
static uint64_t vlk_end_count;

static void vlk_record_call(vlk_context *context) {
    uint64_t target = vlk_pc(context);
    if (++vlk_ordinal > VLK_CALLS) {
        vlk_finish("calls", 0);
    }
    vlk_text("c");
    vlk_hex(target);
    vlk_hex(vlk_sp(context));
    for (int i = 0; i < 8; i++) {
        vlk_hex(vlk_integer_argument(context, i));
    }
    for (int i = 0; i < 8; i++) {
        vlk_hex(vlk_float_argument(context, i));
    }
    __typeof__(vlk_stack_arguments(context)) stack = vlk_stack_arguments(context);
    for (int i = 0; i < VLK_STACK; i++) {
        vlk_hex(stack[i]);
    }
    vlk_text("\n");
    for (int i = 0; i < 8; i++) {
        vlk_pointee("p", (uint64_t)i, vlk_integer_argument(context, i));
    }
    struct vlk_callee callee = vlk_callee_at(target);
    for (int i = 0; i < 8; i++) {
        if (!(callee.strings >> i & 1)) {
            continue;
        }
        const volatile uint8_t *text =
            (const volatile uint8_t *)(uintptr_t)vlk_integer_argument(context, i);
        vlk_text("s");
        vlk_hex((uint64_t)i);
        vlk_text(" ");
        for (int at = 0; at < VLK_STRING; at++) {
            uint8_t byte = text[at];
            vlk_byte(byte);
            if (byte == 0) {
                break;
            }
        }
        vlk_text("\n");
    }
    for (uint64_t i = 0; i < vlk_end_count; i++) {
        if (vlk_ends[i] == target) {
            vlk_finish("trap", target);
        }
    }
    uint64_t integers[2], floats[2];
    for (int i = 0; i < 2; i++) {
        integers[i] = vlk_hash(vlk_seed ^ vlk_ordinal, vlk_result_keys[i]);
        floats[i] = vlk_hash(vlk_seed ^ vlk_ordinal, vlk_result_keys[2 + i]);
    }
    if (callee.result == 1) {
        integers[0] = vlk_integer_argument(context, 0);
    }
    vlk_return(context, integers, floats);
#ifdef __i386__
    if (callee.result == 1) {
        vlk_return_structure(context);
    } else if (callee.result) {
        vlk_return_float(context, callee.result, floats[0]);
    }
#endif
}

static void vlk_fault(int sig, siginfo_t *info, void *opaque) {
    (void)sig;
    vlk_context *context = opaque;
    struct itimerval stopped = {{0, 0}, {0, 0}}, remaining;
    setitimer(ITIMER_VIRTUAL, &stopped, &remaining);
    uintptr_t address = (uintptr_t)info->si_addr;
    if (address == vlk_pc(context)) {
        vlk_record_call(context);
        setitimer(ITIMER_VIRTUAL, &remaining, 0);
        return;
    }
    uintptr_t page = address & ~(uintptr_t)(vlk_page_size - 1);
    int read_only;
    int image = vlk_image_page(page, &read_only);
    if (vlk_mapped(page)) {
        /* Only a write to read-only data faults on a page already mapped. */
        vlk_finish("trap", address);
    }
    int host = VLK_HOST_START <= page && page < VLK_HOST_END;
    if (vlk_page_count < VLK_PAGES && !host) {
        int fixed = vlk_in(vlk_reserved, vlk_reserved_count, page) ? MAP_FIXED : 0;
        void *mapped = mmap((void *)page, vlk_page_size, PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANON | fixed, -1, 0);
        if (mapped == (void *)page) {
            vlk_pages[vlk_page_count++] = page;
            for (long i = 0; i < vlk_page_size; i++) {
                ((uint8_t *)page)[i] = vlk_initial(page + i);
            }
            if (image && read_only) {
                mprotect((void *)page, vlk_page_size, PROT_READ);
            }
            setitimer(ITIMER_VIRTUAL, &remaining, 0);
            return;
        }
        if (mapped != MAP_FAILED) {
            munmap(mapped, vlk_page_size);
        }
    }
    vlk_finish(image ? "conflict" : "unreachable", address);
}

static void vlk_signal(int sig) {
    vlk_finish(sig == SIGVTALRM ? "timeout" : sig == SIGILL || sig == SIGTRAP ? "trap" : "signal", 0);
}

/* The bytes of every page the run mapped that differ from what the
   interpreter reads there before anything writes. */
static void vlk_written(void) {
    for (int i = 0; i < vlk_page_count; i++) {
        uintptr_t page = vlk_pages[i];
        long at = 0;
        while (at < vlk_page_size) {
            if (((uint8_t *)page)[at] == vlk_initial(page + at)) {
                at++;
                continue;
            }
            vlk_text("w");
            vlk_hex(page + at);
            vlk_text(" ");
            long start = at;
            while (at < vlk_page_size && ((uint8_t *)page)[at] != vlk_initial(page + at)) {
                vlk_byte(((uint8_t *)page)[at]);
                at++;
            }
            vlk_text("\n");
            long width = sizeof(uintptr_t);
            for (long word = start & -width; word < at; word += width) {
                vlk_pointee("m", page + word, *(uintptr_t *)(page + word));
            }
        }
    }
}

#ifdef VLK_OWN_MAPPINGS
/* Notes what this program has mapped, where the function would read its
   memory in place of what the interpreter reads there. */
static void vlk_note_own(void) {
    FILE *maps = fopen("/proc/self/maps", "r");
    char line[512];
    while (maps && fgets(line, sizeof line, maps)) {
        uintptr_t start, end;
        char read;
        if (sscanf(line, "%" SCNxPTR "-%" SCNxPTR " %c", &start, &end, &read) == 3 && read == 'r') {
            /* The stack grows. */
            int stack = start <= (uintptr_t)line && (uintptr_t)line < end;
            vlk_add(vlk_occupied, &vlk_occupied_count, stack ? start - (1 << 20) : start, end);
        }
    }
    if (!maps || fclose(maps) != 0) {
        exit(2);
    }
}
#endif

static void vlk_read_image(const char *path) {
    FILE *file = fopen(path, "rb");
    if (!file || fread(&vlk_range_count, 8, 1, file) != 1) {
        exit(2);
    }
    vlk_ranges = calloc(vlk_range_count + 1, sizeof *vlk_ranges);
    for (uint64_t i = 0; i < vlk_range_count; i++) {
        struct vlk_range *range = &vlk_ranges[i];
        uint64_t header[3];
        if (fread(header, 8, 3, file) != 3) {
            exit(2);
        }
        range->start = header[0];
        range->size = header[1];
        range->read_only = header[2];
        uint8_t *bytes = malloc(range->size ? range->size : 1);
        if (fread(bytes, 1, range->size, file) != range->size) {
            exit(2);
        }
        range->bytes = bytes;
    }
    if (fread(&vlk_code_count, 8, 1, file) != 1) {
        exit(2);
    }
    vlk_code = calloc(vlk_code_count + 1, sizeof *vlk_code);
    if (fread(vlk_code, 8, vlk_code_count, file) != vlk_code_count) {
        exit(2);
    }
    fclose(file);
}

/* Leaves the same bytes below the caller's frame before every run: the
   printed code reads them where it leaves something undefined, and they
   would else be what the driver last did there. */
static __attribute__((noinline)) void vlk_fill_stack(void) {
    volatile uint64_t filled[VLK_FILLED / 8];
    for (size_t i = 0; i < VLK_FILLED / 8; i++) {
        filled[i] = 0xaaaaaaaaaaaaaaaaULL;
    }
}

static void vlk_run(unsigned long long (*entry)(const unsigned long long *),
                    const unsigned long long *arguments) {
    /* Frame addresses the function passes lie below this one. */
    volatile uintptr_t top = (uintptr_t)&top;
    vlk_text("h");
    vlk_hex(top);
    vlk_text("\n");
    struct itimerval timer = {{0, 0}, {0, 200000}};
    vlk_fill_stack();
    setitimer(ITIMER_VIRTUAL, &timer, 0);
    uint64_t value = entry(arguments);
    struct itimerval stopped = {{0, 0}, {0, 0}};
    setitimer(ITIMER_VIRTUAL, &stopped, 0);
    vlk_text("v");
    vlk_hex(value);
    vlk_text("\n");
    vlk_pointee("q", 0, value);
}

int main(int argc, char **argv) {
    if (argc != 2 && argc != 3) {
        return 2;
    }
    vlk_page_size = getpagesize();
    vlk_read_image(argv[1]);
    vlk_reserve_binary();
    /* Where the system places a program and its heap differs from one start
       to the next, unless the starter turned that off. */
    int starts = argc == 3 ? atoi(argv[2]) : 1;
    if (vlk_occupied_count > 0 && starts < VLK_STARTS) {
        char next[16];
        snprintf(next, sizeof next, "%d", starts + 1);
        char *arguments[] = {argv[0], argv[1], next, 0};
        execv(argv[0], arguments);
        return 2;
    }
    vlk_records = dup(1);
    int null = open("/dev/null", O_WRONLY);
    if (vlk_records < 0 || null < 0 || dup2(null, 1) < 0) {
        return 2;
    }
    close(null);
    Dl_info program;
    if (!dladdr((const void *)&vlk_read_image, &program)) {
        return 2;
    }
    vlk_program_base = program.dli_fbase;
    /* A fault handled on the run's own stack would leave its frame there. */
    static char handler[VLK_HANDLER];
    stack_t stack = {0};
    stack.ss_sp = handler;
    stack.ss_size = sizeof handler;
    if (sigaltstack(&stack, 0) != 0) {
        return 2;
    }
    int faults[] = {SIGSEGV, SIGBUS};
    for (unsigned i = 0; i < 2; i++) {
        struct sigaction action = {0};
        action.sa_sigaction = vlk_fault;
        action.sa_flags = SA_SIGINFO | SA_NODEFER | SA_ONSTACK;
        sigaddset(&action.sa_mask, SIGVTALRM);
        sigaction(faults[i], &action, 0);
    }
    int stops[] = {SIGILL, SIGTRAP, SIGFPE, SIGVTALRM};
    for (unsigned i = 0; i < 4; i++) {
        struct sigaction action = {0};
        action.sa_handler = vlk_signal;
        action.sa_flags = SA_ONSTACK;
        sigaction(stops[i], &action, 0);
    }
#ifdef VLK_OWN_MAPPINGS
    vlk_note_own();
#endif
    uint64_t entry, count;
    while (scanf(" r %" SCNx64 " %" SCNx64 " %" SCNx64, &entry, &vlk_seed, &count) == 3) {
        unsigned long long arguments[VLK_WORDS] = {0};
        for (uint64_t i = 0; i < count && i < VLK_WORDS; i++) {
            if (scanf(" %llx", &arguments[i]) != 1) {
                return 2;
            }
        }
        if (scanf(" %" SCNx64, &vlk_end_count) != 1 || vlk_end_count > 16) {
            return 2;
        }
        for (uint64_t i = 0; i < vlk_end_count; i++) {
            if (scanf(" %" SCNx64, &vlk_ends[i]) != 1) {
                return 2;
            }
        }
        vlk_length = 0;
        vlk_overflow = 0;
        vlk_ordinal = 0;
        vlk_stop = 0;
        for (int i = 0; i < vlk_occupied_count; i++) {
            vlk_text("o");
            vlk_hex(vlk_occupied[i].start);
            vlk_hex(vlk_occupied[i].end);
            vlk_text("\n");
        }
        if (sigsetjmp(vlk_jump, 1) == 0) {
            vlk_run(vlk_entries[entry], arguments);
        } else {
            struct itimerval stopped = {{0, 0}, {0, 0}};
            setitimer(ITIMER_VIRTUAL, &stopped, 0);
            vlk_text(vlk_stop);
            vlk_hex(vlk_stop_address);
            vlk_text("\n");
        }
        vlk_written();
        while (vlk_page_count > 0) {
            uintptr_t page = vlk_pages[--vlk_page_count];
            if (vlk_in(vlk_reserved, vlk_reserved_count, page)) {
                mmap((void *)page, vlk_page_size, PROT_NONE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1,
                     0);
            } else {
                munmap((void *)page, vlk_page_size);
            }
        }
        if (vlk_overflow) {
            vlk_length = 0;
            vlk_text("overflow\n");
        }
        vlk_text(".\n");
        vlk_send();
    }
    return 0;
}
