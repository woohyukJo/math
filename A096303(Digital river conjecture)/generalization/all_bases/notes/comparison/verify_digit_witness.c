/* Two finite comparisons for common exit and the bounded peak interval.
   Every successful test is checked again at the reported coefficients.
   Compile as C99 with optimization. */
#ifdef NO_HEADERS
int printf(const char *, ...);
int fflush(void *);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
enum { LIMIT=256 };
static int b,D,B,cube,l,cycle[LIMIT],stamp[LIMIT],lag[LIMIT],dig[LIMIT*LIMIT];

static void check(int ok){if(!ok){printf("Invalid certificate\n");exit(1);}}
static int max(int x,int y){return x>y?x:y;}
static int min(int x,int y){return x<y?x:y;}
static int gcd(int x,int y){return y?gcd(y,x%y):x;}
static int mod(int x,int y){int t=x%y;return t<0?t+y:t;}
static int fdiv(int x,int y){return x>=0?x/y:-((-x+y-1)/y);}
static int digit(int x){return dig[x/B]+dig[x%B];}

/* The periodic integer count. full=1 also verifies the signed digit
   identity directly at each input, including negative positions. */
static int witness(int a,int full) {
    int q=gcd(B,l),P=l/q;
    for(int start=0;start<q;start++) {
        int N=1,ok=0;
        for(int it=0;it<5;it++) {
            int n=N,phase=start;
            for(int j=0;j<P;j++) {
                int d=cycle[phase];
                n=max(n,-fdiv(B-22*b+a-1-d,D));
                lag[d]=D*n+a-1-d;
                for(int t=0;t<B;t++) {
                    int bound=min(B-22*b,B-1-t);
                    n=max(n,-fdiv(bound+a-1-d,D));
                    if(n>8*b)return 0;
                    int v=t+1-a+d-D*n;
                    n+=fdiv(t%b+1-a+d+n,b)+fdiv(v,B)-(2*d>D);
                    d=(2*d)%D;
                    if(full) {
                        check(-9*B<=v-t && v-t<=B-22*b && v<B);
                        int z=v+dig[mod(v,B)]+fdiv(v,B)+a-dig[t];
                        check(z==t+2-a+d-D*n);
                    }
                }
                phase=(phase+B)%l;
                check(cycle[phase]==d);
            }
            if(n<=N){ok=1;break;}
            N=n;
        }
        if(!ok)return 0;
    }
    return 1;
}

/* The largest compatible deficit only. F is nondecreasing on a
   residue progression below b^3. */
static int finish(int A,int m) {
    int T=m*B;
    for(int i=0;i<l;i++) {
        int d=cycle[i],v=T-1+lag[d]+B;
        v-=mod(v-(A-1+T-1-d),D);
        for(int j=T-1;j>=0&&v>=0;j--) {
            if(v>=cube)return 0;
            v+=digit(v)-A-digit(j);
        }
        if(v>=0)return 0;
    }
    return 1;
}

static int acquire(int *top) {
    int left=-b/4,right=b/3;
    while(right>left+1) {
        int mid=left+(right-left)/2;
        if(witness(mid,0))right=mid;else left=mid;
    }
    check(right<b/3 && witness(right,1));
    *top=right+1;
    for(int a=right;a<b/3;a++) {
        if(witness(a,0)&&finish(a+1,6)) {
            check(witness(a,1)&&finish(a+1,6));
            return a+1;
        }
    }
    check(0);
    return 0;
}

/* A third high clock digit can be handled by concatenating a known
   two-digit word once the cost is high enough. */
static int word(int x,int d,int a) {
    for(int t=0;t<B;t++) {
        x=max(25*D,x);
        x-=mod(x+a-1-t-d,D);
        if(x>=cube)return cube;
        x+=digit(x)+a-dig[t];
        if(x>=cube)return cube;
        d=(2*d)%D;
    }
    return x;
}
static int small(int a) {
    for(int i=0;i<l;i++)if(word(28*D,cycle[i],a)>25*D)return 0;
    return 1;
}
static int larger(int a,int ref) {
    for(int i=0;i<l;i++) {
        int x=28*D,phase=i;
        for(int j=0;j<b;j++) {
            if(x<=28*D && a-j<=ref && j<b-1) {
                phase=(i+((b-1)*B)%l)%l;
                j=b-1;
                x=28*D;
            }
            if(j>=18 && j<b-1)return 0;
            x=word(x,cycle[phase],a-j);
            if(x>=cube)return 0;
            phase=(phase+B)%l;
        }
        if(x>25*D)return 0;
    }
    return 1;
}
static int bottom(int *two) {
    int lo=-(3*b+7)/8,hi=0;
    while(hi>lo+1) {
        int mid=lo+(hi-lo)/2;
        if(small(mid))lo=mid;else hi=mid;
    }
    check(small(lo));
    *two=lo+1;
    int a=lo;
    while(a+1<=b/4 && larger(a+1,lo))++a;
    if(a>lo)check(larger(a,lo));
    return a+1;
}
int main(void) {
    for(b=128;b<=LIMIT;b++) {
        D=b-1;B=b*b;cube=b*B;
        for(int i=0;i<B;i++)dig[i]=i%b+i/b;
        int step=D&-D;
        for(int y=step;y<D;y+=step) {
            if(stamp[y]==b)continue;
            l=0;
            int d=y;
            do{stamp[d]=b;cycle[l++]=d;d=2*d%D;}while(d!=y);
            int cap,two,lower=bottom(&two),A=acquire(&cap);
            check(lower<=cap && cap<=A);
            printf("%d %d %d %d %d %d %d\n",b,y,l,lower,cap,A,two);
        }
        fflush(0);
    }
    return 0;
}
