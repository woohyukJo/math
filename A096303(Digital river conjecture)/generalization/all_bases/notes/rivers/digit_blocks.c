/* Experimental finite replay for DigitBlocks.
 * Input: the first eight integers of a PhaseCover proposal, then mask=7.
 * The independent sparse replay is always run first by the driver.
 * -DNOCACHE disables reuse. -DRECHECK recomputes and checks every hit.
 */
#ifdef NO_HEADERS
int printf(const char *, ...);
int scanf(const char *, ...);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
#ifndef STEP
#define STEP 32
#endif
enum {BMAX=1024, NC=1024*((1024+STEP-1)/STEP)};
typedef unsigned long long U;
static int b,D,B,cube,tab[BMAX*BMAX],d[BMAX],len;
static int c,C,N,m,kl,ku;
static U recip,vrb;
static int phase;
static int imax(int x,int y){return x>y?x:y;}
static int imin(int x,int y){return x<y?x:y;}
static int flr(int x,int y){return x>=0?x/y:-1-(-1-x)/y;}
static int mod(int x,int y){int p=x%y;return p<0?p+y:p;}
static int ds(int x){
    int j=(int)(((U)x*recip)>>52);return j+tab[x-j*B];
}
static void check(int cnd,int line){
    if(!cnd){printf("error b=%d phase=%d line=%d\n",b,phase,line);exit(1);}
}
#define TEST(x) check((x),__LINE__)
typedef struct {int q0,q1,z0,z1,x0,x1,disp,bucket;} Cell;
typedef struct {int tag; Cell c;} Cache;
static Cache cached[NC];
static int tag;
static U hits[3],misses[3],skip[3],used[3];
static int sample(int K,int sense,int *sel){
    int present[BMAX]={0}, off[BMAX],cnt=0;
    for(int j=0;j<=K;j++)
        for(int i=0;i+j<=K;i++) {
            int h=mod(sense*(j*b+i),len);
            if(!present[h]){present[h]=1;off[cnt++]=h;}
        }
    int seen[BMAX]={0},need=len,n=0;
    if(!K){for(int i=0;i<len;i++)sel[i]=i;return len;}
    while(need>0) {
        int pick=-1,best=0;
        for(int p=0;p<len;p++) {
            int num=0;
            for(int j=0;j<cnt;j++){
                int q=p+off[j];
                num+=!seen[q>=len?q-len:q];
            }
            if(num>best){pick=p;best=num;}
        }
        TEST(pick>=0);
        sel[n++]=pick;
        for(int j=0;j<cnt;j++)seen[(pick+off[j])%len]=1;
        need-=best;
    }
    for(int i=0;i<len;i++)TEST(seen[i]);
    return n;
}

/* type: 0 lower, 1 upper, 2 terminal */
#if defined(__GNUC__) || defined(__clang__)
__attribute__((always_inline))
#endif
static inline int visit(int type,const int *indices,int nsel){
    const int K=type==0?kl:ku;
    const int a=type==0?c-1+K:C-1-K;
    const int J=m*B;
    int states[BMAX];
    for(int idx=0;idx<len;idx++){
        int x=type==0?28*D:(type==1?1-a+d[idx]-D*N:J+B+D*N+C-K-3-d[idx]);
        if(type==0)x-=mod(x+a-1-d[idx],D);
        states[idx]=x;
    }
    const int rows=type==2?m*b-K:b;
    int rotation=0,active=nsel;
    for(int q=0;q<rows;q++){
        int qq=type==2?m*b-1-q:q;
        int resume=type==1&&q>=b-K;
        /* lower restart switch, first 22 upper rows, upper suffix handled
           directly. Terminal steps never combine two high clock cells. */
        int direct= type==1?(q<22||resume):(type==0?(q<=K):0);
#if defined NOCACHE
        direct=1;
#endif
        int j0=type==2 ? J-1-q*b:q*b;
        int y=q*b;
        int top=type==2?C-K+m-1+2*D-q/b:0;
        int yt=type==2?(q%b)*b:y;
        for(int pos=0;pos<nsel;pos++) {
            int idx=indices[pos], p=idx+rotation;if(p>=len)p-=len;
            int x=states[idx];if(type==2&&x<0)continue;
            for(int u=0;u<b;u+=STEP) {
                int end=imin(u+STEP,b);
                int start=x;
                int n=0,z=0;
#ifdef RECHECK
                int checkhit=0,target=0;
#endif
                Cache *key=0;
                if(!direct){
                    int clock=type==2?j0-u:j0+u;
                    n=flr(clock-x,D);
                    z=qq-n;
                    key=&cached[(p*((b+STEP-1)/STEP))+u/STEP];
                    /* n changes by the low-digit shift, z by the next-digit
                       shift. The x interval protects clipping and stopping. */
                    if(key->tag==tag){
                            Cell t=key->c;
                            if((unsigned)(n-t.q0)<=(unsigned)(t.q1-t.q0)&&
                               (unsigned)(z-t.z0)<=(unsigned)(t.z1-t.z0)&&
                               x>=t.x0&&x<=t.x1&&t.bucket==q/b){
                                hits[type]++;skip[type]+=end-u;
#ifdef RECHECK
                                checkhit=1;target=x+t.disp;
#else
                                x+=t.disp;goto done;
#endif
                            }
                    }
                }
                {
                int lo0=D,hi0=0,lo1=D,hi1=0,x0=-cube,x1=cube,slack=32*B;
                for(int t=u;t<end;t++) {
                    int i=y+t;
                    if(type==0) {
                        int floor=i<=K*b?28*D:25*D;
                        int lift=x<=floor-D;
                        if(lift)x+=D*((floor-x)/D);
                        if(x<0||x+K>=cube)return 0;
                        if(!direct){
                            if(lift)x1=imin(x1,floor-x);
                            x0=imax(x0,floor-D+1-x);
                            x1=imin(x1,cube-1-K-x);
                        }
                    } else if(type==1) {
                        int ceiling=imin(B-1,i+B-22*b);
                        int lower=x>ceiling;
                        if(lower)x-=D*((x-ceiling+D-1)/D);
                        if(x-i< -16*B+K*b)return 0;
                        if(resume){
                            int prev=d[(p+t)%len];
                            if(i+1-a+prev-x+D*((B-i)/b)>D*N)return 0;
                        }
                        if(!direct) {
                            if(lower)x0=imax(x0,ceiling-D+1-x);
                            x1=imin(x1,ceiling-x);
                            slack=imin(slack,x-i+16*B-K*b);
                        }
                    } else {
                        if(x<0 || x+K>=cube)return 0;
                        if(!direct){
                            x0=imax(x0,-x);x1=imin(x1,cube-1-K-x);
                        }
                    }
                    int op=x+(type==1?16*B:0);
                    int high=(int)(((U)op*recip)>>52);
                    int pair=op-high*B;
                    if(!direct) {
                        int mid=(int)(((U)pair*vrb)>>42);
                        int low=pair-mid*b;
                        lo0=imin(lo0,low);hi0=imax(hi0,low);
                        lo1=imin(lo1,mid);hi1=imax(hi1,mid);
                    }
                    int dig=tab[pair]+high-(type==1?16:0);
                    if(type==2){
                        x+=dig+tab[yt+t]-top;
                        if(x<0){
#ifdef RECHECK
                            TEST(!checkhit);
#endif
                            int j=j0-t;used[2]+=t-u+1;
                            if(!(x+K<0||(j>K*b&&C+ds(j-1)>=3*K)))return 0;
                            active--;goto completed_row;
                        }
                        if(!direct)x0=imax(x0,-x);
                    }else{
                        x+=dig+a-tab[yt+t];
                        if(type==0 && x+K>=cube)return 0;
                        if(type==0 && !direct)x1=imin(x1,cube-1-K-x);
                    }
                }
#ifdef RECHECK
                if(checkhit){ TEST(x==target);goto done; }
#endif
                used[type]+=end-u;
                if(!direct){
                    misses[type]++;
                    key->tag=tag;
                    key->c=(Cell){n-lo0,n+imin(D-hi0,slack/D),z-lo1,z+D-hi1, start+x0,start+x1,x-start,q/b};
                }
                }
                done:;
            }
            completed_row:
            states[idx]=x;
        }
        if(!active)return 1;
        rotation=(rotation+b)%len;
    }
    if(type==2)return 0;
    for(int pos=0;pos<nsel;pos++) {
        int idx=indices[pos], x=states[idx],j=(idx+rotation)%len;
        if(type==0&&x+K>25*D)return 0;
        if(type==1&&x<B+1-a+d[j]-D*N)return 0;
    }
    return 1;
}
int main(void) {
    int last=0,seed,mask;
    while(scanf("%d %d %d %d %d %d %d %d %d",&b,&seed,&c,&C,&N,&m,&kl,&ku,&mask)==9){
        TEST(128<=b&&b<=BMAX);
        D=b-1;B=b*b;cube=B*b;
        TEST(seed>0&&seed<D&&seed%(D&-D)==0);
        TEST(3*C<=b&&4*(C-1)>=-b&&c<=C&&2*(c-1)>=-b&&c-1+kl<=0);
        TEST(kl>=0&&ku>=0&&kl<=b/16&&ku<=b/16);
        TEST(2<=N&&N<=16*b&&1<=m&&m<=b-17&&mask==7);
        if(ku>0){
            int R=(N+b-1)/b,k=R*b-N;
            TEST(k>=(b+1)/2+ku-C+3&&k<=b-R-ku-2);
        }
        if(last!=b)for(int i=0;i<B;i++)tab[i]=i/b+i%b;
        last=b;
        recip=((1ULL<<52)+B-1)/B;
        vrb=((1ULL<<42)+b-1)/b;
        len=0;phase=seed;
        do {TEST(len<D);d[len++]=phase;phase=2*phase%D;}while(phase!=seed);
        printf("%d %d ",b,seed);
        int lower[BMAX],upper[BMAX];
        int nl=sample(kl,1,lower),nu=sample(ku,-1,upper);
        for(int type=0;type<3;type++)hits[type]=misses[type]=skip[type]=used[type]=0;
        tag++; if(mask&1)TEST(visit(0,lower,nl));
        tag++; if(mask&2)TEST(visit(1,upper,nu));
        tag++; if(mask&4)TEST(visit(2,upper,nu));
        for(int type=0;type<3;type++)
            printf("%llu %llu %llu %llu ",hits[type],misses[type],skip[type],used[type]);
        printf("\n");
    }
    return 0;
}
