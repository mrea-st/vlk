// Structures whose layout depends on the size of a pointer or on the alignment of a 64-bit
// member, each read through a pointer so that its definition is printed.
struct link { struct link *next; int value; void (*run)(struct link *, int); short tag; };
struct table { int count; struct link *slots[4]; char last; };
struct wide { int first; long long middle; char last; double ratio; };
struct nested { char kind; struct wide inner; struct link *owner; int after; };
struct rows { short used; struct wide row[3]; int after; };
union word { struct link *link; int number; };
struct tagged { int kind; union word word; long long stamp; };
struct flags { unsigned low : 3; unsigned high : 7; char *name; int after; };
struct __attribute__((packed)) tight { char kind; int value; long long stamp; short end; };

#define KEEP __attribute__((noinline))
KEEP int read_link(struct link *p) { return p->next->value + p->tag; }
KEEP void call_link(struct link *p, int x) { p->run(p->next, x); p->value = x; }
KEEP int read_table(struct table *p, int i) { return p->count + p->slots[1]->value + p->slots[i & 3]->tag + p->last; }
KEEP long long read_wide(struct wide *p) { return p->first + p->middle + p->last; }
KEEP void write_wide(struct wide *p, double r) { p->ratio = r; p->middle = 1; p->last = 2; }
KEEP long long read_nested(struct nested *p) { return p->kind + p->inner.middle + p->inner.last + p->owner->value + p->after; }
KEEP long long read_rows(struct rows *p, int i) { return p->used + p->row[i].middle + p->row[1].last + p->after; }
KEEP long long read_tagged(struct tagged *p) { return p->kind + p->word.link->value + p->stamp; }
KEEP int read_flags(struct flags *p) { return p->low + p->high + p->name[0] + p->after; }
KEEP long long read_tight(struct tight *p) { return p->kind + p->value + p->stamp + p->end; }
KEEP int step(struct link *p, int n) { int s = 0; for (int i = 0; i < n; i++) s += p[i].value; return s; }
