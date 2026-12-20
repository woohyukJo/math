/* Arithmetic cross-check of the largest two types of comparisons.
   Compute a dense G(x)-x table (75 MB) directly and read reverse
   costs by counting the trailing zeroes of the clock.
   The forward test uses preimages of the allowed bounded end set. */
#ifdef LEAN_CLANG
int printf(const char*, ...);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
#define require(test) do { if (!(test)) { printf("failure: %d\n",__LINE__); exit(1); } } while (0)
#define SIZE 75000000
static unsigned char delta[SIZE],weight[SIZE];
static unsigned char good[2][6652];

static int s(int n) {
    int weight0=n;
    for (int m=n/9;m;m/=9) weight0-=8*m;
    return weight0;
}

static void init(void) {
    int peak=0;
    for (int x=0;x<SIZE;x++) {
        int a=s(x);
        require(a>=0 && a<=72);
        weight[x]=(unsigned char)a;
        if (x+a>peak) peak=x+a;
        require(0<=peak-x && peak-x<=72);
        delta[x]=(unsigned char)(peak-x);
    }
}

static void reverse(int a,int b,int n,int start,int limit) {
    for (int extra=0;extra<2;extra++) {
        int x=start, cost=8*n, q=1;
        for (int i=0;i<n;i++) q*=9;
        for (int j=q-1;j>=0;--j) {
            if (j<65536 || j%32768==0) require(cost==s(j));
            require(x>=0 && x<SIZE);
            x+=delta[x]+b-cost-extra;
            if(x<a)x=a;
            require(x<=limit);
            if (j==0) break;
            --cost;
            for(int y=j;y%9==0;y/=9) cost+=8;
        }
        require(!extra || x<=start);
    }
    printf("reverse %d verified\n",b);
}

static void forward(int H,int p,int cap) {
    int n=1, highest=0;
    for(int t=0;t<p;t++) n*=9;
    for(int x=0;x<=H;x++) if(s(x)>highest)highest=s(x);
    for(int c=0;c<=highest;c++) {
        unsigned char *f=good[0],*g=good[1],*tmp;
        for(int x=0;x<=cap;x++) f[x]=x<=H;
        for(int j=n-1;j>=0;j--) {
            for(int x=0;x<=cap;x++) {
                int y=x+weight[x]-weight[j]-c;
                g[x]=(y<0||(y<=cap&&f[y]));
                require(x>H||g[x]);
            }
            tmp=g;g=f;f=tmp;
        }
    }
    printf("backward verification of all forward entries: %d\n",H);
}

static void carries(void) {
    for(int k=5;k<1000000;) {
        int upper=k+k/16,top=0,x=0;
        for (int j=8*upper-1;j>=0;--j) {
            require(x>=0 && x<SIZE);
            int y=x+delta[x]-1;
            if(y<8*upper-3)y=8*upper-3;
            x=y-weight[j];
            if(x<0)x=0;
            if(x>top)top=x;
        }
        require(top && top+1<=40*k);
        int lag=top+1;
        for(int i=0;i<4 && lag>=8;i++) {
            int r=lag-i;
            require(r>=1 && r<SIZE);
            lag+=1+delta[r-1]-8*k+i;
        }
        require(lag<8);
        k=upper+1;
    }
    printf("grouped carry bounds verified\n");
}

int main(void) {
    init();
    reverse(80016,0,4,118535,120118);
    reverse(80016,2,5,533461,538092);
    reverse(80016,7,9,10708618,74772231);
    forward(96,4,819);
    forward(768,5,6651);
    carries();
    return 0;
}
