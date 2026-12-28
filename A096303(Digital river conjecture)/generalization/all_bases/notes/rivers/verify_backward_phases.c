/* Exact final-input test for BackwardPhases.md. Compile as C99 with -O3.
   The four columns are generated and checked by verify_backward_phases.py. */
#ifdef NO_HEADERS
int printf(const char *, ...);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

/* base, least residue on the negative lift, period, tested length */
static const int cases[][4] = {
    {147, 2, 9, 6},
    {147, 6, 9, 6},
    {147, 18, 9, 6},
    {147, 26, 9, 6},
    {147, 34, 9, 6},
    {147, 50, 9, 6},
    {154, 9, 8, 6},
    {154, 27, 8, 6},
    {154, 33, 8, 6},
    {154, 57, 8, 6},
    {186, 1, 36, 7},
    {186, 3, 36, 7},
    {186, 5, 36, 7},
    {186, 9, 36, 7},
    {186, 19, 36, 7},
    {210, 1, 90, 8},
    {210, 3, 90, 8},
    {210, 11, 18, 8},
    {210, 19, 10, 8},
    {222, 3, 24, 9},
    {222, 5, 24, 9},
    {222, 11, 24, 9},
    {222, 55, 24, 9},
    {231, 50, 11, 9},
    {246, 21, 12, 10},
    {258, 1, 16, 10},
    {258, 3, 16, 10},
    {258, 7, 16, 10},
    {258, 11, 16, 10},
    {258, 15, 16, 10},
    {258, 23, 16, 10},
    {258, 43, 16, 10},
    {324, 1, 72, 13},
    {324, 3, 72, 13},
    {324, 5, 72, 13},
    {324, 9, 72, 13},
    {366, 13, 36, 14},
    {366, 27, 36, 14},
    {370, 69, 20, 15},
    {378, 1, 84, 15},
    {378, 3, 84, 15},
    {546, 1, 36, 21}
};

enum { MAX_B = 546, CAP = 1024 };
static int b, D, period, low, phase[MAX_B], sums[MAX_B*MAX_B];
static int saved[MAX_B][MAX_B], calls, max_size, largest_clock;

static void require(int condition) {
    if (!condition) {
        printf("Invalid arithmetic or storage bound\n");
        exit(1);
    }
}

static int F(int v) {
    int square = b*b;
    require(0 <= v && v/square < square);
    return v + sums[v/square] + sums[v%square];
}

/* i is the phase immediately preceding the deadline tag. */
static int survives(int i, int a, int horizon) {
    int first[CAP], second[CAP], *curr = first, *next = second;
    int r = (a-1-phase[i]+D)%D, size = 0;
    ++calls;
    for (int v = r; v <= D+a-1; v += D)
        if (F(v) <= D+a-1) curr[size++] = v;
    for (int j = 1; j <= horizon && size; ++j) {
        int count = 0;
        if (--i < 0) i = period-1;
        r = (a-1+j-phase[i]+D)%D;
        for (int p = 0; p < size; ++p) {
            int y = curr[p] + D + a + sums[j];
            require(y/(b*b) < b*b && (y-2*r)%D == 0);
            /* s(v) is in [0,4D] and congruent to r. */
            for (int digit = r; digit <= 4*D && digit <= y; digit += D) {
                int v = y-digit;
                if (F(v) != y) continue;
                require(v%D == r && count < CAP);
                next[count++] = v;
            }
        }
        if (count > max_size) max_size = count;
        if (j > largest_clock) largest_clock = j;
        int *tmp = curr;
        curr = next;
        next = tmp;
        size = count;
    }
    return size > 0;
}

static int possible(int i, int a, int horizon) {
    int *value = &saved[i][a];
    if (*value < 0) *value = survives(i,a,horizon);
    return *value;
}

static int search(int n, int horizon) {
    require(0 < n && n < period && horizon < b*b);
    for (int i = 0; i < period; ++i)
        for (int a = 6; a <= low+3; ++a) saved[i][a] = -1;
    for (int s = 0; s < period; ++s) {
        int last = 6, j;
        for (j = 0; j < n; ++j) {
            int i = (s+j)%period;
            int a = last > 6 ? last-1 : 6;
            for (; a <= low+2; ++a) {
                if (phase[i] > a && 2*phase[i]-D+1 < a) continue;
                if (possible(i,a,horizon) || possible(i,a+1,horizon)) break;
            }
            if (a > low+2) break;
            last = a;
        }
        if (j == n) return 1;
    }
    return 0;
}

int main(void) {
    int total = (int)(sizeof(cases)/sizeof(cases[0])), left = 0;
    for (int k = 0; k < total; ++k) {
        b = cases[k][0];
        D = b-1;
        period = cases[k][2];
        int d = cases[k][1], n = cases[k][3];
        require(128 <= b && b <= MAX_B && 1 <= period && period < b);
        low = 0;
        for (int i = 0; i < period; ++i) {
            phase[i] = d;
            if (2*d < D && d > low) low = d;
            d = 2*d%D;
        }
        require(d == phase[0] && low >= 6);
        for (int v = 0; v < b*b; ++v) sums[v] = v/b + v%b;
        if (search(n,6*b)) {
            printf("At 6b still possible: %d/%d\n",b,phase[0]);
            if (!search(n,20*b)) continue;
            printf("At 20b still possible: %d/%d\n",b,phase[0]);
            if (!search(n,40*b)) continue;
            printf("Unexcluded base %d, residue %d\n",b,phase[0]);
            ++left;
        }
    }
    printf("%d cycles, %d remaining, %d tests, largest list %d, last clock %d\n",
           total,left,calls,max_size,largest_clock);
    return left != 0;
}
