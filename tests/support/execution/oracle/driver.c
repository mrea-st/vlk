/* Runs one printed function on the inputs of each trial, as the IR
   interpreter runs the lifted function: memory nothing wrote holds the
   image's data, or else the trial's hash; each call to anything outside the
   function faults where nothing is mapped, is recorded, and returns the
   values the interpreter gives a call of that ordinal.

   The host header before this file supplies vlk_context and its register
   access; the function's translation unit supplies vlk_entry, the callees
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
#define VLK_OUTPUT (1 << 22)

struct vlk_range {
    uint64_t start, size, read_only;
    const uint8_t *bytes;
};

static struct vlk_range *vlk_ranges;
static uint64_t vlk_range_count;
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
    return (uint8_t)vlk_hash(vlk_seed, address);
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
static void vlk_pointee(const char *tag, uint64_t value) {
    Dl_info info;
    if (value == 0 || !dladdr((const void *)(uintptr_t)value, &info) ||
        info.dli_fbase != vlk_program_base) {
        return;
    }
    vlk_text(tag);
    vlk_text(" ");
    for (int at = 0; at < 64; at++) {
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

static int vlk_callee_strings(uint64_t target) {
    for (unsigned i = 0; i < vlk_callee_count; i++) {
        if (vlk_callees[i].address == target) {
            return (int)vlk_callees[i].strings;
        }
    }
    return 0;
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
    const uint64_t *stack = vlk_stack_arguments(context);
    for (int i = 0; i < 8; i++) {
        vlk_hex(stack[i]);
    }
    vlk_text("\n");
    for (int i = 0; i < 8; i++) {
        char tag[4] = {'p', ' ', (char)('0' + i), 0};
        vlk_pointee(tag, vlk_integer_argument(context, i));
    }
    int strings = vlk_callee_strings(target);
    for (int i = 0; i < 8; i++) {
        if (!(strings >> i & 1)) {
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
    vlk_return(context, integers, floats);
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
    if (vlk_page_count < VLK_PAGES) {
        void *mapped = mmap((void *)page, vlk_page_size, PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANON, -1, 0);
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
            while (at < vlk_page_size && ((uint8_t *)page)[at] != vlk_initial(page + at)) {
                vlk_byte(((uint8_t *)page)[at]);
                at++;
            }
            vlk_text("\n");
        }
    }
}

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
    fclose(file);
}

static void vlk_run(unsigned long long (*entry)(const unsigned long long *),
                    const unsigned long long *arguments) {
    /* Frame addresses the function passes lie below this one. */
    volatile uintptr_t top = (uintptr_t)&top;
    vlk_text("h");
    vlk_hex(top);
    vlk_text("\n");
    struct itimerval timer = {{0, 0}, {0, 200000}};
    setitimer(ITIMER_VIRTUAL, &timer, 0);
    uint64_t value = entry(arguments);
    struct itimerval stopped = {{0, 0}, {0, 0}};
    setitimer(ITIMER_VIRTUAL, &stopped, 0);
    vlk_text("v");
    vlk_hex(value);
    vlk_text("\n");
    vlk_pointee("q", value);
}

int main(int argc, char **argv) {
    if (argc != 2) {
        return 2;
    }
    vlk_read_image(argv[1]);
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
    vlk_page_size = getpagesize();
    int faults[] = {SIGSEGV, SIGBUS};
    for (unsigned i = 0; i < 2; i++) {
        struct sigaction action = {0};
        action.sa_sigaction = vlk_fault;
        action.sa_flags = SA_SIGINFO | SA_NODEFER;
        sigaddset(&action.sa_mask, SIGVTALRM);
        sigaction(faults[i], &action, 0);
    }
    int stops[] = {SIGILL, SIGTRAP, SIGFPE, SIGVTALRM};
    for (unsigned i = 0; i < 4; i++) {
        struct sigaction action = {0};
        action.sa_handler = vlk_signal;
        sigaction(stops[i], &action, 0);
    }
    uint64_t entry, count;
    while (scanf(" r %" SCNx64 " %" SCNx64 " %" SCNx64, &entry, &vlk_seed, &count) == 3) {
        unsigned long long arguments[32] = {0};
        for (uint64_t i = 0; i < count && i < 32; i++) {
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
            munmap((void *)vlk_pages[--vlk_page_count], vlk_page_size);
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
