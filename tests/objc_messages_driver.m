#import <objc/NSObject.h>
#include <stdarg.h>
#include <stdint.h>
#include <string.h>

/* Calls the printed C of tests/objc_messages.m and checks what its messages pass and return. */
struct Point { double x, y; };
struct Frame { struct Point origin, size; };
struct Range { long first, last, step; };

static id receiver, class_receiver;
static double numbers[4];
static long words[4];
static const void *format;

@interface Item : NSObject
@end
@implementation Item
+ (Item *)itemWithNumber:(long)number {
  class_receiver = self;
  words[0] = number;
  return receiver;
}
+ (Item *)itemWithFormat:(const void *)text, ... {
  extern const void *numbered, *labels;
  va_list list;
  va_start(list, text);
  class_receiver = self;
  format = text;
  if (text == numbered) {
    words[0] = va_arg(list, long);
    words[1] = (long)va_arg(list, id);
  } else if (text == labels) {
    words[0] = va_arg(list, int);
    numbers[0] = va_arg(list, double);
  }
  va_end(list);
  return receiver;
}
+ (Item *)itemWithObjects:(id)first, ... {
  va_list list;
  va_start(list, first);
  class_receiver = self;
  for (id each = first; each; each = va_arg(list, id)) words[words[3]++] = (long)each;
  va_end(list);
  return receiver;
}
- (Item *)next { return receiver; }
- (long)number { return self == receiver ? 40 : 2; }
- (double)weight { return 0.75; }
- (void)setWeight:(double)weight of:(long)number {
  numbers[0] = weight;
  words[0] = number;
}
- (struct Point)middle { return (struct Point){1.5, 2.25}; }
- (struct Range)span { return (struct Range){10, 90, 2}; }
- (struct Frame)bounds { return (struct Frame){{5, 6.5}, {7, 8}}; }
- (float)size { return 0.5f; }
@end

@interface Box : NSObject
@end
@implementation Box
- (long)size { return 3; }
@end

@interface Distant : NSObject
@end
@implementation Distant
- (double)value { return 1.25; }
- (float)scaled:(float)scale { return scale * 3 + 0.5f; }
- (struct Point)center { return (struct Point){4.5, 8}; }
- (struct Frame)frame { return (struct Frame){{1, 2}, {16.5, 32}}; }
- (struct Range)range { return (struct Range){100, 350, 7}; }
- (void)move:(struct Point)by times:(int)count {
  numbers[0] = by.x;
  numbers[1] = by.y;
  words[0] = count;
}
@end

void CFLog(int level, const void *text, ...) {
  va_list list;
  va_start(list, text);
  format = text;
  words[0] = level;
  words[1] = va_arg(list, long);
  words[2] = va_arg(list, int);
  va_end(list);
}

extern long sum(id, id);
extern long second_number(id);
extern id make(long);
extern void keep(id *, id);
extern id formatted(long, id);
extern id listed(id, id);
extern void doubled(id, long);
extern void report(id);
extern void labelled(long, double);
extern double doubled_value(id);
extern float scaled_twice(id, float);
extern double center_sum(id);
extern double right_edge(id);
extern long range_length(id);
extern void moved(id, double, int);
extern double middle_sum(id);
extern long span_length(id);
extern double far_edge(id);
extern double weight(id);
extern double sizes(id, id);
extern const void *numbered, *reported;

static int failed;
#define CHECK(condition)                              \
  do {                                                \
    if (!(condition)) {                               \
      failed = 1;                                     \
      printf("%d: %s\n", __LINE__, #condition);       \
    }                                                 \
    memset(numbers, 0, sizeof numbers);               \
    memset(words, 0, sizeof words);                   \
    format = 0;                                       \
    class_receiver = 0;                               \
  } while (0)
extern int printf(const char *, ...);

int main(void) {
  receiver = [Item new];
  id item = [Item new], box = [Box new], remote = [Distant new], place = 0;
  Class class = [Item class];
  CHECK(sum(receiver, item) == 42);
  CHECK(sum(item, 0) == 2);
  CHECK(second_number(item) == 40);
  CHECK(make(6) == receiver && class_receiver == class && words[0] == 7);
  keep(&place, item);
  CHECK(place == receiver);
  id made = formatted(-5000000000, item);
  CHECK(made == receiver && class_receiver == class && format == numbered &&
        words[0] == -5000000000 && words[1] == (long)item);
  made = listed(item, box);
  CHECK(made == receiver && class_receiver == class && words[0] == (long)item &&
        words[1] == (long)box && words[2] == (long)item && words[3] == 3);
  doubled(item, 9);
  CHECK(numbers[0] == 1.5 && words[0] == 9);
  report(item);
  CHECK(format == reported && words[0] == 4 && words[1] == 2 && words[2] == 9);
  labelled(-12, 6.5);
  CHECK(class_receiver == class && words[0] == -12 && numbers[0] == 6.5);
  CHECK(doubled_value(remote) == 2.5);
  CHECK(doubled_value(0) == 0);
  CHECK(scaled_twice(remote, 2) == 21);
  CHECK(center_sum(remote) == 12.5);
  CHECK(right_edge(remote) == 17.5);
  CHECK(range_length(remote) == 250);
  moved(remote, 3.5, 4);
  CHECK(numbers[0] == 3.5 && numbers[1] == 1 && words[0] == 5);
  CHECK(middle_sum(item) == 3.75);
  CHECK(span_length(item) == 80);
  CHECK(far_edge(item) == 14.5);
  CHECK(weight(item) == 0.75);
  CHECK(sizes(item, box) == 3.5);
  return failed;
}
