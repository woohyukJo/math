/* Integer certificate for the bounded range in CellCeiling.md.
   C99, single-threaded. The full check takes no arguments. Two arguments
   select an inclusive subinterval to reproduce part of the certificate.
   cc -O3 -std=c99 verify_cell_ceiling.c -o verify_cell_ceiling
*/
#ifdef NO_HEADERS
int printf(const char *, ...);
int atoi(const char *);
int fflush(void *);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef long long i64;
#define REQUIRE(p) do { if (!(p)) { \
    printf("Failed at b=%d, line %d\n", b, __LINE__); exit(1); \
} } while (0)
enum { ROWS = 1800, COLS = 513, LEVELS = 6 };
static int b, m, width, height;
static int memo[LEVELS][ROWS][COLS];

static int maximum(int a, int c) { return a > c ? a : c; }
static int ceildiv(i64 a, i64 c) { return (int)(a < 0 ? a/c : (a+c-1)/c); }

/* Full word of length b, in the original integer coordinates. */
static int bottom(int a, int r) {
    int x = (int)((i64)b*b*r/m);
    int j = 0, edge = b*b;
    for (int i = 0; i < b; ++i) {
        if (x >= edge) { ++j; edge += b*b; }
        REQUIRE(x < edge && j < 24);
        int q = x/b, low = q-j*b;
        int carry = b-3 + ((!low && q) ? b-1 : 0);
        int peak = q*b + j+low + maximum(2*(x-q*b), carry);
        x = maximum(x, peak + a-i);
    }
    return ceildiv((i64)x*m, b*b);
}

static int cell(int k, int a, int r) {
    REQUIRE(r >= 0 && r <= m);
    int *cached = 0;
    if (k < height) {
        int row = ceildiv(maximum(0, a+b), width);
        REQUIRE(row < ROWS);
        cached = &memo[k][row][r];
        if (*cached) return *cached - 1;
        a = row*width-b;
    }
    REQUIRE(-b <= a && a <= 8*b);
    int result;
    if (k == 1) {
        result = bottom(a, r);
    } else {
        /* A lower bound on b^k is enough in the crossing allowance. */
        int scale = k == 2 ? b*b : (b < 1200 ? b*b*b : 1700000000);
        int y = b*r, j = 0, edge = b*m;
        for (int i = 0; i < b; ++i) {
            if (y >= edge) { ++j; edge += b*m; }
            REQUIRE(y < edge && j < 24);
            int q = y/m, d = y-q*m;
            int next = a + q-(b-1)*j-i;
            int cross = (k+1)*(b-1) + next-2;
            int start = maximum(d, ceildiv(cross*m, scale));
            y = q*m + cell(k-1, next, start);
        }
        result = ceildiv(y, b);
    }
    REQUIRE(r <= result && result < 25*m);
    if (cached) *cached = result+1;
    return result;
}

static int test(int k, int grid, int coeffs) {
    m = grid;
    height = k;
    width = ceildiv(b, coeffs);
    REQUIRE(m < COLS && height < LEVELS);
    for (int i = 1; i < height; ++i)
        for (int j = 0; j < ROWS; ++j)
            for (int d = 0; d <= m; ++d) memo[i][j][d] = 0;
    const int trial[] = {110, 104, 90, 125, 120, 100, 80, 133, 148, 67, 55, 43};
    for (int i = 0; i < 12; ++i) {
        int r = m*trial[i]/1000;
        REQUIRE(40*r >= m && 5*r <= m);
        if (cell(k, b/2+4, r) <= m+r) return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    int first = 128, last = 4095, count[5] = {0};
    REQUIRE(argc == 1 || argc == 3);
    if (argc == 3) { first = atoi(argv[1]); last = atoi(argv[2]); }
    REQUIRE(128 <= first && first <= last && last <= 4095);
    for (b = first; b <= last; ++b) {
        if (test(3, 96, 96)) ++count[0];
        else if (test(4, 128, 96)) ++count[1];
        else if (test(4, 192, 144)) ++count[2];
        else if (test(4, 384, 192)) ++count[3];
        else if (test(5, 512, 192)) ++count[4];
        else { printf("unresolved b=%d\n", b); return 1; }
        if (b % 64 == 63 || b == last) {
            printf("%d..%d : %d %d %d %d %d\n", first, b,
                   count[0], count[1], count[2], count[3], count[4]);
            fflush(0);
        }
    }
    return 0;
}
