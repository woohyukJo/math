/* Base-nine finite checks. C99. Example: cc -std=c99 -O3 verify.c -o verify
   Only arithmetic on nonnegative ints, except where signed as specified.
   The CHECK macro remains active even with NDEBUG.  All arrays are bounded.
   LEAN_CLANG is for the minimal C compiler bundled in the Windows Lean SDK. */
#ifdef LEAN_CLANG
int printf(const char*, ...);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

#define CHECK(e) do { if (!(e)) { printf("failure on line %d\n",__LINE__); exit(1); } } while (0)
#define POW 59049
#define CAP 531441
#define K0 79999
static int s[CAP],g[POW];
static int ma(int a,int b) { return a>b?a:b; }

static int sum(int n) {
    CHECK(n>=0);
    /* The quotient of a nonnegative 32-bit int by 9^5 is < 9^5. */
    return s[n/POW]+s[n%POW];
}

static int G(int n) {
    CHECK(0<=n && n<1000000000);
    if (n<POW) return g[n];
    int q=n/POW, t=n%POW;
    /* Earlier whole blocks cannot compete with the last complete one:
       the block length exceeds the maximum possible prefix digit sum. */
    return q*POW+ma(39+s[q-1],s[q]+g[t]);
}

static void reverse(int coeff,int width,int B,int U) {
    for (int high=1;high>=0;--high) {
        int x=B,peak=B;
        for (int j=width-1;j>=0;--j) {
            x=ma(80016,G(x)+coeff-high-sum(j));
            peak=ma(peak,x);
        }
        CHECK(peak<=U && (!high || x<=B));
        printf("reverse %d high %d end %d peak %d\n",coeff,high,x,peak);
    }
}

/* A bit set for points above H. At every clock all inputs below or at
   H are possible. A negative result ends the corresponding run. */
static unsigned char states[2][6700];
static void forward(int H,int n,int upper) {
    int maxC=0,peak=H;
    for (int i=0;i<=H;i++) maxC=ma(maxC,s[i]);
    for (int c=0;c<=maxC;c++) {
        unsigned char *a=states[0],*b=states[1];
        int top=H;
        for (int i=0;i<n;i++) {
            int newtop=H;
            for (int x=H+1;x<=upper;x++) b[x]=0;
            for (int x=0;x<=top;x++) {
                if (x>H && !a[x]) continue;
                int y=x+s[x]-s[i]-c;
                CHECK(y<=upper);
                if (y>H) { b[y]=1; newtop=ma(newtop,y); }
            }
            peak=ma(peak,newtop); top=newtop;
            unsigned char *tmp=a; a=b; b=tmp;
        }
        CHECK(top==H);
    }
    printf("forward %d maxC %d peak %d\n",H,maxC,peak);
}

static void small(void) {
    int losses=0;
    for (int k=1,L=9;k<=4;k++,L*=9)
        for (int d=1;d<=8;d++)
            for (int u=1;u<=8*k;u++)
                for (int z=0;z<=8*k && z<(9-d)*L;z++) {
                    if ((z+u)%8) continue;
                    int C=d*L,t=C-u,y=C+z;
                    CHECK(t>=0);
                    y+=s[y]+1-s[t]; t++;
                    if (y>=t) continue;
                    ++losses;
                    while (y<t) {
                        CHECK(0<=y && t+1<C+L);
                        y+=s[y]+1-s[t]; t++;
                    }
                    CHECK(y<9*L);
                }
    printf("small aligned losses %d\n",losses);
}

static void carry(void) {
    int groups=0;
    for (int lo=5;lo<1000000;) {
        int hi=lo+lo/16;
        int R=0,M=0;
        for (int j=8*hi-1;j>=0;j--) {
            R=ma(8*hi-2,G(ma(0,R-1)))-sum(j);
            M=ma(M,R);
        }
        CHECK(0<M && M<=40*lo);
        int y=M, j=0;
        while (j<4 && y+j>=8) {
            CHECK(y>=1);
            y=1+G(y-1)-8*lo+s[j];
            j++;
        }
        CHECK(y+j<8);
        ++groups; lo=hi+1;
    }
    printf("carry groups %d\n",groups);
}

static int cur[CAP],next[CAP],stamp[CAP];
static void insert(int y,int i,int *n) {
    if (y>=0 && y<=i && stamp[y]!=i+1) {
        stamp[y]=i+1;
        CHECK(*n<CAP);
        next[(*n)++]=y;
    }
}

static void cap(void) {
    int size=0,peak=0;
    for (int j=0;j<CAP;j++) {
        int n=0;
        for (int x=0;x<48-s[j];x++) insert(x,j,&n);
        for (int r=0;r<size;r++) {
            int x=cur[r];
            insert(x+s[x]+1-s[j],j,&n);
        }
        size=n; peak=ma(peak,size);
        for (int r=0;r<size;r++) cur[r]=next[r];
    }
    CHECK(size==0);
    printf("cap final empty, peak set size %d\n",peak);
}

static void early(void) {
    int n=0,i;
    for (int j=0;j<6000;j++) stamp[j]=0;
    for (i=1;i<5000;i++) {
        if (i<=1000)
            for (int x=i%8;x<i;x+=8) cur[n++]=x;
        int m=0;
        for (int r=0;r<n;r++) {
            int x=cur[r],y=x+s[x]+1-s[i];
            CHECK(-40<=y && y<=5100);
            insert(y,i,&m);
        }
        n=m;
        for (int r=0;r<n;r++) cur[r]=next[r];
        if (n==0 && i>=1000) break;
    }
    CHECK(n==0);
    printf("early done by %d\n",i+1);
}

static void base(void) {
    int n=0;
    for (int i=0;i<CAP;i++) stamp[i]=0;
    for (int y=-(K0/2);y<=120118;y++) cur[n++]=y;
    int steps=0;
    for (int t=4782969;t>4523903;t--) {
        int m=0;
        for (int i=0;i<n;i++) {
            int x=cur[i];
            int y=x+(x>=0 ? sum(x) : K0-sum(-1-x))-sum(t-1);
            CHECK(y>=-K0 && y<CAP-K0);
            steps++;
            if (stamp[y+K0]!=t) {
                stamp[y+K0]=t;
                CHECK(m<CAP);
                next[m++]=y;
            }
        }
        n=m;
        for (int j=0;j<n;j++) cur[j]=next[j];
    }
    CHECK(n==1 && cur[0]==30365);
    printf("base time 4523903 result %d updates %d\n",cur[0],steps);
}

int main(void) {
    for (int i=1;i<CAP;i++) s[i]=s[i/9]+i%9;
    for (int i=1;i<POW;i++) g[i]=ma(g[i-1],i+s[i]);
    reverse(0,6561,118535,120118);
    reverse(2,59049,533461,538092);
    reverse(7,387420489,10708618,74772231);
    forward(96,6561,819);
    forward(768,59049,6651);
    small(); carry(); cap(); early(); base();
    printf("All base-nine checks passed.\n");
    return 0;
}
