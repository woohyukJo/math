/* Uniform certificate for b >= 4096 in CellCeiling.md.
   cc -O3 -std=c99 verify_uniform_ceiling.c -o verify_uniform_ceiling
   All tests are by integer inequalities. */
#ifdef NO_HEADERS
int printf(const char *, ...);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef long long i64;
enum { B = 4096, A = 1024, M = 2048, J = 128, T = 64 };
#define ONE (1LL << 32)
#define REQUIRE(p) do { if (!(p)) {printf("Failed at %d\n", __LINE__); exit(1);} } while (0)
typedef struct { int num, den; } rate;
static rate bound[3][6*A+1];

static int imax(int a, int b) { return a > b ? a : b; }
static i64 max64(i64 a, i64 b) { return a > b ? a : b; }
static i64 up(i64 a, i64 d) { return a > 0 ? (a+d-1)/d : a/d; }

/* The height at ceil(b*i/J), in units b^(k+1), is at most
   ceil(b*i/J)/b + z[i]/ONE. At a new edge try the current integer
   band and the one above, raising the initial bound if necessary. */
static int word(int k, int c, int r) {
    REQUIRE(0 <= r && r < M);
    if (k == 0) return imax(r, imax(M,2*r) + c*(M/A));
    if (r == 0) r = 1;  /* includes the allowance upon a fresh crossing */
    i64 z[J+1];
    for (int i=1; i<=J; ++i) z[i] = 64*ONE;
    z[0] = r*(ONE/M);
    for (int i=0; i<J; ++i) {
        if (z[i] >= 63*ONE) continue;
        i64 t = i*(ONE/J);
        int first = (int)((t + z[i])/ONE);
        REQUIRE(0 <= first && first <= 64);
        for (int j=first; j<=first+1; ++j) {
            i64 a = max64(z[i], j*ONE + ((k==1 && j>0) ? ONE/B : 0) - t);
            i64 base = c*(ONE/A) + a - j*ONE + (j+1+(k>=2))*(ONE/B);
            int p = imax(-2*A, (int)up(base,ONE/A));
            for (int l=1; i+l<=J; l*=2) {
                i64 h = l*(ONE/J);
                while (p <= 4*A) {
                    rate R = bound[k-1][p+2*A];
                    if (R.den == 0) break;
                    int u = R.num-R.den;
                    REQUIRE(R.den <= T && R.num >= 0 && R.num <= 16*R.den);
                    i64 d = up(imax(0,u)*h, R.den);
                    if (base+d > p*(ONE/A)) {
                        p = (int)up(base+d,ONE/A);
                        continue;
                    }
                    i64 w = a + up(u*h+(R.den+imax(u,-u))*(ONE/B), R.den);
                    w = max64(w, r*(ONE/M)-t-h);
                    if (w < z[i+l]) z[i+l]=w;
                    break;
                }
            }
        }
    }
    if (z[J] >= 63*ONE) return -1;
    return (int)up(ONE+z[J], ONE/M);
}

/* The orbit of the selected upper images need not be an actual orbit.
   Any two of its points give an upper bound for the translation number
   of the nondecreasing lift. An unavailable bound is simply omitted. */
static rate rotation(int k, int c) {
    int x=0, past[T+1];
    rate best = {0,0};
    for (int n=0; n<=T; ++n) {
        int repeat=0;
        for (int s=0; s<n; ++s) {
            int num = (x-past[s]+M-1)/M;
            int den = n-s;
            if (num <= 16*den && (!best.den || num*best.den < best.num*den)) {
                best.num=num; best.den=den;
            }
            if ((x-past[s])%M==0) repeat=1;
        }
        if (repeat || n==T) break;
        past[n]=x;
        int r = x%M;
        int y = word(k,c,r);
        if (y<0) break;
        REQUIRE(y>=r && y<=65*M);
        x += y-r;
    }
    return best;
}

int main(void) {
    for (int k=0; k<3; ++k) {
        int cnt=0;
        for (int c=-2*A; c<=(4-k)*A; ++c) {
            rate R=rotation(k,c);
            bound[k][c+2*A]=R;
            cnt+=R.den>0;
        }
        printf("Order %d, %d upper rates\n",k,cnt);
    }
    const int c = A/2 + 4*A/B;
    for (int r=M/20; r<=M/4; ++r) {
        int y=word(3,c,r);
        if (y>=0 && y<=M+r) {
            printf("b >= %d, coefficient <= %d/%d, input %d/%d, peak <= %d/%d\n",
                   B,c,A,r,M,y,M);
            return 0;
        }
    }
    printf("No closing interval\n");
    return 1;
}
