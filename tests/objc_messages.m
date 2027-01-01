@protocol NSObject
@end
struct Point { double x, y; };
struct Frame { struct Point origin, size; };
struct Range { long first, last, step; };
@protocol Remote
- (double)value;
- (float)scaled:(float)scale;
- (struct Point)center;
- (struct Frame)frame;
- (struct Range)range;
- (void)move:(struct Point)by times:(int)count;
@end
__attribute__((objc_root_class))
@interface Item <NSObject> { Class isa; }
+ (Item *)itemWithNumber:(long)number;
+ (Item *)itemWithFormat:(const void *)format, ...;
+ (Item *)itemWithObjects:(Item *)first, ...;
- (Item *)next;
- (long)number;
- (double)weight;
- (void)setWeight:(double)weight of:(long)number;
- (struct Point)middle;
- (struct Range)span;
- (struct Frame)bounds;
- (float)size;
@end
@implementation Item
+ (Item *)itemWithNumber:(long)number { return 0; }
+ (Item *)itemWithFormat:(const void *)format, ... { return 0; }
+ (Item *)itemWithObjects:(Item *)first, ... { return 0; }
- (Item *)next { return self; }
- (long)number { return 7; }
- (double)weight { return 0.5; }
- (void)setWeight:(double)weight of:(long)number {}
- (struct Point)middle { return (struct Point){1, 2}; }
- (struct Range)span { return (struct Range){1, 9, 2}; }
- (struct Frame)bounds { return (struct Frame){{1, 2}, {3, 4}}; }
- (float)size { return 0.5f; }
@end
__attribute__((objc_root_class))
@interface Box <NSObject> { Class isa; }
- (long)size;
@end
@implementation Box
- (long)size { return 3; }
@end
long sum(Item *first, Item *second) {
  return [first number] + [second number];
}
long second_number(Item *item) { return [[item next] number]; }
Item *make(long number) { return [Item itemWithNumber:number + 1]; }
void keep(Item *__strong *place, Item *item) { *place = [item next]; }
Item *formatted(long number, Item *item) {
  return [Item itemWithFormat:__builtin___CFStringMakeConstantString("%ld: %@"), number, item];
}
Item *listed(Item *first, Item *second) {
  return [Item itemWithObjects:first, second, first, (Item *)0];
}
void doubled(Item *item, long number) { [item setWeight:[item weight] * 2 of:number]; }
extern void CFLog(int level, const void *format, ...);
void report(Item *item) {
  CFLog(4, __builtin___CFStringMakeConstantString("number %ld of %d"), [item number], 9);
}
void labelled(long number, double weight) {
  [Item itemWithFormat:__builtin___CFStringMakeConstantString("%d of %.2f"), (int)number, weight];
}
double doubled_value(id<Remote> remote) { return [remote value] * 2; }
float scaled_twice(id<Remote> remote, float scale) {
  return [remote scaled:[remote scaled:scale]] + 1;
}
double center_sum(id<Remote> remote) {
  struct Point center = [remote center];
  return center.x + center.y;
}
double right_edge(id<Remote> remote) {
  struct Frame frame = [remote frame];
  return frame.origin.x + frame.size.x;
}
long range_length(id<Remote> remote) {
  struct Range range = [remote range];
  return range.last - range.first;
}
void moved(id<Remote> remote, double x, int count) {
  [remote move:(struct Point){x, 1} times:count + 1];
}
double middle_sum(Item *item) {
  struct Point middle = [item middle];
  return middle.x + middle.y;
}
long span_length(Item *item) {
  struct Range span = [item span];
  return span.last - span.first;
}
double far_edge(Item *item) {
  struct Frame bounds = [item bounds];
  return bounds.origin.y + bounds.size.y;
}
double weight(Item *item) { return [item weight]; }
double sizes(Item *item, Box *box) { return [item size] + [box size]; }
int main(void) { return (int)sum(0, 0); }
