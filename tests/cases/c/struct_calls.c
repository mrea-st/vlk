/* One structure passed between functions: each reads a few of its fields, some through
   arrays inside it, and a second structure reaches it through a pointer field. */
struct counts { unsigned short freq; unsigned short len; };

struct state {
    struct stream *owner;
    unsigned char *window;
    unsigned long pending;
    int level;
    unsigned int lookahead;
    unsigned int position;
    struct counts tree[16];
    unsigned short bits;
    int valid;
    long start;
};

struct stream {
    const unsigned char *next;
    unsigned int avail;
    struct state *state;
    long total;
};

void state_tally(struct state *s, unsigned char symbol) {
    s->tree[symbol & 15].freq++;
    s->pending++;
}

int state_fill(struct state *s, int flush) {
    while (s->lookahead < 4) {
        if (s->owner->avail == 0) return flush;
        s->window[s->position + s->lookahead] = *s->owner->next++;
        s->owner->avail--;
        s->lookahead++;
    }
    return 0;
}

int state_step(struct state *s, int flush) {
    if (state_fill(s, flush) != 0 || s->lookahead == 0) return -1;
    state_tally(s, s->window[s->position]);
    s->position++;
    s->lookahead--;
    s->bits = (unsigned short)(s->bits << 1 | (s->level & 1));
    if (s->start < 0) s->start = s->position;
    return s->valid;
}

int stream_run(struct stream *strm, int flush) {
    struct state *s = strm->state;
    if (s == 0 || s->owner != strm) return -2;
    int result = state_step(s, flush);
    strm->total += (long)s->pending;
    return result;
}
