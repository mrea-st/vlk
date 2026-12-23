/* Arguments pushed for calls, in functions that keep no frame register on i386. */
int fill(int *values, int count) {
    values[count - 1] = count;
    return count;
}

int plain(int a, int b) {
    int box[4];
    box[0] = a;
    box[1] = b;
    fill(box, 4);
    fill(box + 1, 3);
    return box[2] + a;
}
