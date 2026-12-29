/* Rules 7739 and 14125 read four cells, x[i-1..i+2]. Their state graphs agree on
   every ring of 1 to 24 cells and differ on 25.

   Usage: cc -O3 -o four_cells experiments/zoo/four_cells.c && ./four_cells
   Needs about 130 MB.

   Rule 14125 is Rule 7739 read backwards, so its graph is that of S^-1 F, where F
   is Rule 7739 and S shifts the ring by one cell. For a state x on a loop of F let
   L be the first time F^L x is a shift S^d x, and p the least period of x. The loop
   through x has length L*p/gcd(p,d) under F and L*p/gcd(p,d-L) under S^-1 F. If the
   two lengths agree for every such x, the graphs are isomorphic (see the paper).
   At 25 cells the loop lengths of both rules are counted directly and differ. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint32_t u32;
static int n;
static u32 full, *mark;

static u32 rot(u32 x, int d) {            /* (rot(x,d))_i = x_{i-d}, bit i is cell i */
    d = ((d % n) + n) % n;
    return d ? (x << d | x >> (n - d)) & full : x;
}

static u32 step(int rule, u32 x) {
    u32 a = rot(x, 1), b = x, c = rot(x, -1), d = rot(x, -2), y = 0;
    for (int w = 0; w < 16; w++)
        if (rule >> w & 1)
            y |= (w & 8 ? a : ~a) & (w & 4 ? b : ~b) & (w & 2 ? c : ~c) & (w & 1 ? d : ~d);
    return y & full;
}

static long gcd(long a, long b) { while (b) { long t = a % b; a = b; b = t; } return a; }

/* Visit every loop once. Count loops by length, and return how many loops change
   length when S^-1 is composed with the rule. */
static long loops(int rule, long *count, long cap) {
    long changed = 0;
    u32 id = 0;
    memset(mark, 0, ((size_t)full + 1) * sizeof *mark);
    memset(count, 0, cap * sizeof *count);
    for (uint64_t s = 0; s <= full; s++) {
        if (mark[s]) continue;
        u32 x = (u32)s;
        for (id++; !mark[x]; x = step(rule, x)) mark[x] = id;
        if (mark[x] != id) continue;      /* ran into a loop already visited */
        long length = 0, first = 0;
        int p = 1, d = -1;
        while (rot(x, p) != x) p++;
        u32 y = x;
        do {
            y = step(rule, y);
            length++;
            for (int e = 0; d < 0 && e < p; e++)
                if (rot(x, -e) == y) { d = e; first = length; }   /* F^L x = S^d x */
        } while (y != x);
        if (length != first * p / gcd(p, d)) { puts("loop length formula failed"); exit(1); }
        if (length >= cap) { puts("loop longer than the table"); exit(1); }
        count[length]++;
        long drift = (((d - first) % p) + p) % p;
        changed += first * p / gcd(p, drift) != length;
    }
    return changed;
}

int main(void) {
    enum { CAP = 1 << 22 };
    static long a[CAP], b[CAP];
    int back = 0;
    for (int w = 0; w < 16; w++)
        back |= (7739 >> ((w & 1) << 3 | (w & 2) << 1 | (w & 4) >> 1 | w >> 3) & 1) << w;
    if (back != 14125) return 1;
    mark = malloc(((size_t)1 << 25) * sizeof *mark);
    if (!mark) return 1;
    for (n = 1; n <= 25; n++) {
        full = (1u << n) - 1;
        long changed = loops(7739, a, CAP);
        if (n < 25 ? changed != 0 : changed == 0) { printf("unexpected at %d\n", n); return 1; }
    }
    n = 25;
    loops(14125, b, CAP);
    puts("Widths 1 to 24: every loop keeps its length, so the graphs are isomorphic.");
    puts("Width 25, loops by length where the rules differ:");
    int differ = 0;
    for (long k = 0; k < CAP; k++)
        if (a[k] != b[k]) { differ = 1; printf("  length %ld: %ld for 7739, %ld for 14125\n", k, a[k], b[k]); }
    return !differ;
}
