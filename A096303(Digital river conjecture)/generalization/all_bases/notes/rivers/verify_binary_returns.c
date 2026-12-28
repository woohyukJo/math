/* Finite phase screen in BinaryReturns.md. Compile as C99 with -O3.
   No digital-river trajectories are enumerated. */
#ifdef NO_HEADERS
int printf(const char *, ...);
int fflush(void *);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
enum { LIMIT = 65536 };
static int stamp[LIMIT], orbit[LIMIT], lower[LIMIT], upper[LIMIT], queue[2*LIMIT];

static int gcd(int a, int b) {
    while (b) { int t=a%b; a=b; b=t; }
    return a;
}

static int possible(int b, int l, int m, int count) {
    int G=1, u=l;
    for (;;) {
        int g=gcd(u,b);
        if (g==1) break;
        G*=g;
        u/=g;
    }
    for (int i=0; i<G; ++i) {
        lower[i]=6;
        upper[i]=m+2;
    }
    for (int i=0, j=0; i<l; ++i) {
        int x=orbit[i], v=2*x-b+2;
        if (x>m+2) {
            if (v<upper[j]) upper[j]=v;
        } else if (v<6 && x>lower[j]) {
            lower[j]=x;
        }
        if (++j==G) j=0;
    }
    if (G<=count) {
        int y=6;
        for (int k=0; k<2; ++k) {
            for (int j=0; j<G; ++j) {
                --y;
                if (lower[j]>y) y=lower[j];
                if (y>upper[j]) return 0;
            }
        }
        return 1;
    }
    /* Longest feasible suffix, with a deque of undominated lower bounds. */
    int first=0, last=0, start=0;
    for (int i=0; i<G+count-1; ++i) {
        int j=i<G ? i : i-G;
        int need=lower[j]+i, cap=upper[j]+i;
        while (last>first) {
            int t=queue[last-1];
            if (lower[t<G?t:t-G]+t > need) break;
            --last;
        }
        queue[last++]=i;
        while (last>first) {
            int t=queue[first];
            if (lower[t<G?t:t-G]+t<=cap) break;
            start=t+1;
            ++first;
        }
        if (i+1-start>=count) return 1;
    }
    return 0;
}

int main(void) {
    int total=0, one=0, two=0, extra=0;
    for (int b=4096; b<LIMIT; ++b) {
        int D=b-1, step=D&-D, R=0;
        while ((1<<R)<b) ++R;
        int count=b/(5*R)-2;
        for (int y=step; y<D; y+=step) {
            if (stamp[y]==b) continue;
            int x=y, m=0, len=0, bits=0;
            do {
                if (!x || stamp[x]==b) return 2;
                stamp[x]=b;
                orbit[len++]=x;
                x*=2;
                if (x<D) {
                    ++bits;
                    if (x/2>m) m=x/2;
                } else x-=D;
            } while (x!=y);
            ++total;
            if (!possible(b,len,m,count)) continue;
            if (bits==1) ++one;
            else if (y<=2 && D%y==0 && D/y>=3 &&
                     ((D/y-1)&(D/y-2))==0) ++two;
            else {
                ++extra;
                printf("Unexpected b %d first %d period %d\n",b,y,len);
            }
        }
    }
    printf("Cycles %d, one low %d, signed powers %d, other %d\n",
           total,one,two,extra);
    return extra ? 1 : 0;
}
