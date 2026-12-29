/* Candidate search for PhaseCover. Every success can be replayed by the
 * separate integer verifier replay_phase_cover.c. Base range 128..1024.
 * Compile as C99, adding -DNO_HEADERS for the bundled clang on Windows. */
#ifdef NO_HEADERS
int printf(const char *, ...);
int scanf(const char *, ...);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
enum { IMAX=1024 };
enum { capH=16 };
static int b,D,B,CB,seeds[IMAX],l,tab[IMAX*IMAX];
typedef unsigned long long U;
static U jobs[3],cells[3];
static int mod(int x,int m) {int r=x%m;return r<0?r+m:r;}
static void check(int ok){if(!ok){printf("check failed\n");exit(3);}}
/* q=floor(x/B) for 0 <= x < b^3. The ceiling reciprocal is exact
 * because b^5 < 2^52. Also x*recip < (b+1)*2^52 < 2^64. */
static U recip;
static int digit(int x) {
    int q=(int)(((U)x*recip)>>52);
    return q+tab[x-B*q];
}
static int signed_digit(int x){
    int y=x+capH*B;
    int q=(int)(((U)y*recip)>>52);
    return q-capH+tab[y-B*q];
}
/* Greedy translates of the allowed time shifts on the phase circle. */
static int sample(int K,int sense,int *sel){
    int present[IMAX]={0}, off[IMAX],cnt=0;
    for(int j=0;j<=K;j++)
        for(int i=0;i+j<=K;i++) {
            int h=mod(sense*(j*b+i),l);
            if(!present[h]){present[h]=1;off[cnt++]=h;}
        }
    int seen[IMAX]={0},need=l,n=0;
    while(need>0) {
        int pick=-1,best=0;
        for(int p=0;p<l;p++) {
            int num=0;
            for(int j=0;j<cnt;j++){
                int q=p+off[j];
                num+=!seen[q>=l?q-l:q];
            }
            if(num>best){pick=p;best=num;}
        }
        check(pick>=0);
        sel[n++]=pick;
        for(int j=0;j<cnt;j++)seen[(pick+off[j])%l]=1;
        need-=best;
    }
    for(int i=0;i<l;i++)check(seen[i]);
    return n;
}
static int lower(int p,int c,int k) {
    int x=28*D,a=c-1+k;
    jobs[0]++;
    for(int i=0;i<B;i++) {
        int floor=(i<=k*b?28:25)*D;
        int v=x;
        if(i==0||v<floor)v=floor-mod(floor+a-1-i-p,D);
        if(v+k>=CB||v<0){cells[0]+=i;return 0;}
        x=v+digit(v)+a-tab[i];
        if(x+k>=CB){cells[0]+=i+1;return 0;}
        p=2*p-D*(2*p>D);
    }
    cells[0]+=B;
    return x+k<=25*D;
}
/* Work with the signed height. The only n-values needed for the
 * closure test are on the final kb inputs and at the output. */
static int upper(int p,int C,int k,int N){
    int a=C-1-k, need=D*N;
    int v=1-a+p-D*N;
    jobs[1]++;
    for(int i=0;i<B;i++) {
        int bound=B-22*b+i;
        if(bound>=B)bound=B-1;
        if(v>bound)v-=D*((v-bound+D-1)/D);
        if(v-i< -capH*B+k*b){cells[1]+=i;return (capH+1)*b;}
        if(i>=B-k*b) {
            int residue=i+1-a+p-v+D*((B-i)/b);
            if(need<residue)need=residue;
        }
        v+=signed_digit(v)+a-tab[i];
        p=2*p-D*(2*p>D);
    }
    int end=B+1-a+p-v;
    if(need<end)need=end;
    cells[1]+=B;
    check(need%D==0);
    return need/D;
}
static int finish(int p,int C,int k,int N,int m){
    int J=m*B,v=J+B+N*D+C-k-3-p;
    jobs[2]++;
    for(int j=J-1;j>=k*b;j--) {
        if(v<0||v+k>=CB){cells[2]+=J-1-j;return 0;}
        v+=digit(v)-(C-k)-digit(j);
        if(v<0){
            cells[2]+=J-j;
            return v+k<0||(j>k*b&&C+digit(j-1)>=3*k);
        }
    }
    cells[2]+=J-k*b;
    return 0;
}

static int imin(int x,int y){return x<y?x:y;}
static int imax(int x,int y){return x>y?x:y;}
static int ceilc[2*IMAX+1];
static int L[IMAX],H[IMAX],nL,nH;
static int ntries,c,C,r,k,m,tentN;
static int inactive(int x){return x>=IMAX;}
static int test(int A,int kl,int ku){
    int T=ceilc[IMAX+A];
    if(inactive(T)||T-1+kl>0)return 0;
    check(T<=A && -b<=2*(T-1) && kl>=0 && ku>=0 && 16*kl<=b && 16*ku<=b
          && A<=b/3 && 4*(A-1)>=-b);
    ntries++;
    nL=sample(kl,1,L);
    for(int i=0;i<nL;i++)if(!lower(seeds[L[i]],T,kl))return 0;
    nH=sample(ku,-1,H);
    int offset=(b+1)/2+ku-A+3;
    int N=2,need=0,it;
    for(it=0;it<16;it++){
        if(ku>0) {
            int R=(N+offset+b-1)/b;
            int z=R*b-offset;
            if(R>capH)return 1;
            int cap=R*b-(b-R-ku-2);
            N=imax(cap,N);
            if(N>z)return 1;
        }
        if(N>capH*b)return 1;
        need=N;
        for(int i=0;i<nH;i++) {
            int f=upper(seeds[H[i]],A,ku,N);
            need=imax(need,f);
            if(need>capH*b)return 1;
        }
        if(need<=N)break;
        N=need;
    }
    if(it==16)return 1;
    for(int t=6;t<=10;t+=4) {
        int ok=1;
        for(int i=0;i<nH;i++)
            if(!finish(seeds[H[i]],A,ku,N,t)){ok=0;break;}
        if(ok){
            c=T;C=A;r=kl;k=ku;m=t;tentN=N;
            return 3;
        }
    }
    return 2;
}
/* This search only proposes certificates. Neither finding the optimum
 * nor monotonicity of solver success is assumed by the verification. */
static int find(void){
    int paid=imax(2,(b+49)/50-6);
    int u=imin(l-1,b/130),v=imin(l-1,b/195);
    int z=test(paid+u,v,u);
    if(z==3)return 1;
    if(l>16&&z==0&&b>=257){
        int u2=imin(l-1,b/180),v2=imin(l-1,b/280);
        int p=imax(2,(b+59)/60-6);
        if(test(p+u2,v2,u2)==3)return 2;
    }
    if(l>16&&z==1 && paid<=3){
        if(test(paid+2,v,1)==3)return 2;
    }
    int lo=1-b/2,hi=2;
    while(hi>lo+1) {
        int h=lo+(hi-lo)/2;
        if(lower(seeds[0],h,0))lo=h;else hi=h;
    }
    /* D0 is only a one-phase proposal for a lower bound. */
    int D0=lo;
    int gs=0;
    for(int a=b/3;a>=1-b/4;a--) {
        int t=ceilc[IMAX+a];
        if(t>D0)continue;
        if(gs==0&&a-paid>=4&&l>8) {
            int k1=imin(l-1,imin(b/16,(a-paid)/2));
            int r1=imin(l-1,imin(b/16,(a-paid)/3));
            if(a-r1>=paid && test(a-r1,r1,k1)==3)return 2;
        }
        z=test(a,0,0);
        if(z==3)return 3;
        gs++;
        if(z!=0||gs>=8)break;
    }
    return 0;
}
int main(void){
    int last=0,p;
    while(scanf("%d %d",&b,&p)==2){
        check(128<=b&&b<=IMAX&&p>=1&&p<b-1);
        D=b-1;B=b*b;CB=B*b;
        recip=((1ULL<<52)+B-1)/B;
        if(last!=b)for(int i=0;i<B;i++)tab[i]=i%b+i/b;
        last=b;
        int d=p;
        l=0;do{check(l<b);seeds[l++]=d;d=d*2%D;}while(d!=p);
        for(int i=0;i<3;i++)jobs[i]=cells[i]=0;
        for(int i=0;i<=2*IMAX;i++)ceilc[i]=IMAX;
        for(int i=1-b/4;i<=b/3;i++)
            check(scanf("%d",&ceilc[IMAX+i])==1);
        ntries=0;c=C=k=r=m=tentN=nL=nH=0;
        int code=find();
        printf("%d %d %d %d %d %d %d %d %d %d %d %llu %llu %llu %llu %llu %llu %d %d\n",b,p,c,C,tentN,m,r,k,l,code,ntries,jobs[0],jobs[1],jobs[2],cells[0],cells[1],cells[2],nL,nH);
    }
    return 0;
}
