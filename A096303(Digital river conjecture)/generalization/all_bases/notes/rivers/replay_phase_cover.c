/* Replay sparse certificates using signed count arithmetic, or replay
 * every initial phase with no shifts. Compile as C99. */
#ifdef NO_HEADERS
int printf(const char *, ...);
int scanf(const char *, ...);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
enum { LIMIT=1024 };
typedef unsigned long long Tick;
static Tick count_low,count_top,count_rev;
static int b,D,B,cube,cycle[LIMIT],len,sum[LIMIT*LIMIT];
static int modulo(int x,int q){int r=x%q;return r<0?r+q:r;}
static int down(int x,int q){return x>=0?x/q:-1-((-1-x)/q);}
static int ds(int x){return x/B+sum[x%B];}
static int imin(int x,int y){return x<y?x:y;}
static int imax(int x,int y){return x>y?x:y;}
static int start,mode;
static void check(int ok,int line){
    if(!ok){printf("Failed at line %d, b=%d seed=%d mode=%d\n",line,b,start,mode);exit(3);}
}
#define TEST(c) check((c),__LINE__)

/* Generate a covering and check every individual representation. */
static int cover(int K,int sign,int *list){
    int best_cost[LIMIT],selections=0;
    for(int a=0;a<len;a++)best_cost[a]=B;
    for(int h=0;h<=K*b;h++) {
        if(h/b+h%b>K) continue;
        int a=modulo(sign*h,len);
        if(h<best_cost[a])best_cost[a]=h;
    }
    int done[LIMIT]={0},off[LIMIT],noff=0,left=len;
    for(int a=0;a<len;a++)if(best_cost[a]<B)off[noff++]=a;
    if(K==0){for(int j=0;j<len;j++)list[j]=j;return len;}
    while(left>0) {
        int best=-1,score=0;
        for(int u=0;u<len;u++) {
            int n=0;
            for(int k=0;k<noff;k++)n+=1-done[(u+off[k])%len];
            if(n>score){score=n;best=u;}
        }
        TEST(best>=0);
        list[selections++]=best;
        for(int u=0;u<len;u++){
            int h=best_cost[modulo(u-best,len)];
            if(h>=B || done[u])continue;
            TEST(h/b+h%b<=K && (u-best-sign*h)%len==0);
            left--;done[u]=1;
        }
    }
    return selections;
}
static void lower(int phase,int c,int K) {
    int a=c-1+K,x=28*D;
    TEST(a<=0);
    for(int i=0;i<B;i++){
        int f=(i<=K*b?28:25)*D;
        int w=imax(f,x);
        w-=modulo(w+a-1-i-phase,D);
        TEST(w>=0 && w+K<cube);
        x=w+ds(w)+a-sum[i];
        TEST(x+K<cube);
        phase=2*phase%D;
    }
    TEST(x+K<=25*D);
    count_low+=B;
}
static void forward(int d,int C,int K,int N){
    int a=C-1-K,n=N;
    for(int t=0;t<B;t++){
        int L=imin(B-22*b,B-1-t);
        n=imax(n,-down(L+a-1-d,D));
        if(!t)TEST(n==N);
        if(t>=B-K*b)TEST(n+(B-t)/b<=N);
        int v=t+1-a+d-D*n;
        TEST(v-t>=-16*B+K*b && v-t<=B-22*b && v<B);
        int hi=down(v,B);
        int y=v+sum[modulo(v,B)]+hi+a-sum[t];
        n=n-(2*d>D)+down(t%b+1-a+d+n,b)+hi;
        d=2*d%D;
        TEST(y==t+2-a+d-D*n);
    }
    TEST(n<=N);
    count_top+=B;
}
static void backward(int d,int C,int K,int N,int m){
    int J=m*B,cap=J-1+D*N+C-K-2-d+B;
    int v=cap-modulo(cap-(C-K-1+J-1-d),D);
    TEST(v==cap);
    for(int j=J-1;j>=K*b;j--){
        TEST(v>=0 && v+K<cube);
        v=v+ds(v)-(C-K)-ds(j);
        if(v<0){
            TEST(v+K<0 || (j>K*b && C+ds(j-1)>=3*K));
            count_rev+=J-j;
            return;
        }
    }
    TEST(0);
}
int main(void){
    int c,C,N,m,L,R,last=0;
    while(scanf("%d %d %d %d %d %d %d %d %d",&mode,&b,&start,&c,&C,&N,&m,&L,&R)==9){
        TEST(mode==0||mode==1);
        TEST(128<=b && b<=LIMIT);
        D=b-1;B=b*b;cube=b*B;
        if(last!=b){for(int z=0;z<B;z++)sum[z]=z/b+z%b;last=b;}
        TEST(0<start && start<D && start%(D&-D)==0);
        TEST(1<=m && m<=b-17 && 4*(C-1)>=-b&&3*C<=b);
        TEST(c<=C && 2*(c-1)>=-b && c-1+L<=0);
        TEST(0<=L && L<=b/16 && 0<=R && R<=b/16);
        TEST(2<=N&&N<=16*b);
        if(R>0){
            int digit=(N+b-1)/b,q=digit*b-N;
            TEST((b+1)/2+R-C+3<=q && q<=b-digit-R-2);
        }
        len=0;
        int d=start;
        do{
            TEST(len<D);
            cycle[len++]=d;
            d=2*d%D;
        }while(d!=start);
        /* Mode 1 is the extra regression, rerunning the target rules
         * from every phase, even those omitted by the theorem. */
        if(mode==1)L=R=0;
        count_low=count_top=count_rev=0;
        int ls[LIMIT],us[LIMIT];
        int a=cover(L,1,ls),h=cover(R,-1,us);
        for(int i=0;i<a;i++)lower(cycle[ls[i]],c,L);
        for(int i=0;i<h;i++){
            forward(cycle[us[i]],C,R,N);
            backward(cycle[us[i]],C,R,N,m);
        }
        printf("%d %d %d %d %d %d %llu %llu %llu\n",mode,b,start,len,a,h,count_low,count_top,count_rev);
    }
    return 0;
}
