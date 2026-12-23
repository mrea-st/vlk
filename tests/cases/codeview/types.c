/* What CodeView records apart from plain structures: enumerations, bit-fields, unions, types without a name, and data. */
enum level { LOW = -3, HIGH = 7, WIDE = 100000 };
union cell {
    int number;
    float real;
    struct { short low, high; } halves;
};
struct bits { unsigned char low : 3; unsigned char high : 5; };
struct holder {
    enum level level;
    union cell cell;
    struct bits bits[2];
    int (*handler)(int, void *);
    struct { int hidden; } inner;
    union { int left; float right; };
    long long tail;
    unsigned first : 3;
    unsigned second : 7;
    const char *const *names;
};

int counter = 3;
static int calls;
struct holder shared;

int use(struct holder *holder, enum level level) {
    calls++;
    return holder->cell.number + level + counter + calls + shared.left;
}

int level_of(union cell cell) { return cell.number; }
