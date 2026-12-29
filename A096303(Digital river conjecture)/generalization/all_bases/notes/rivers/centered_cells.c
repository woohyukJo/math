/* Inverse tests for CenteredCells. The signed coordinate x is relative
 * to a multiple of Q=b^3. All values at a clock share one residue. */
#ifdef NO_HEADERS
int printf(const char *, ...);int scanf(const char *, ...);void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

enum { LIMIT=128, SLOTS=4096, HIGH=16 };
static int b,D,Q,U,V,A,len,d[LIMIT],shift[LIMIT];
static unsigned short s[LIMIT*LIMIT*LIMIT];
typedef struct {int lo,hi;} Interval;
static Interval buf[2][SLOTS];
static int peak,lead,charts;
#define ck(e) do{if(!(e)){printf("failed at %d, b=%d, A=%d\n",__LINE__,b,A);exit(13);}}while(0)
static int mod(int v){int x=v%D;return x<0?x+D:x;}
static int gcd1(int u,int v){return v?gcd1(v,u%v):u;}
static int index_at(int p,int t){
    int j=(p+t)%len;
    return j<0?j+len:j;
}
static int residue(int p,int t){return mod(d[index_at(p,t)]+t-A+1);}
static void append(Interval *a,int *n,int lo,int hi){
    if(hi<lo)return;
    if(*n&&lo<=a[*n-1].hi+D){
        if(hi>a[*n-1].hi)a[*n-1].hi=hi;
        return;
    }
    ck(*n<SLOTS);
    a[(*n)++]=(Interval){lo,hi};
}
/* Largest x=r mod D in [0,Q) with x+s(x)<=v, or r-D if empty. */
static int last(int v,int r){
    if(v<r)return r-D;
    int x=v<Q?v:Q-1;
    x-=mod(x-r);
    while(x>=0&&x+s[x]>v)x-=D;
    return x;
}
static void bound(int x,int t){
    ck(x<=Q-(HIGH+1)*D&&x-t<=Q-b-1);
}

/* Pull the unsafe set back. On the high half-cell, negative inputs
 * allow every larger order, so the image only has a lower bound. */
static int pull(int p,int k,int end,int check){
    const int K=D*k,high=k==HIGH;
    int r=residue(p,V),top=V+end-1;
    Interval *a=buf[0],*z=buf[1];
    top-=mod(top-r);
    int n=1;
    a[0]=(Interval){-4*Q,top};
    if(check){bound(top,V);++charts;}
    int j=index_at(p,V);
    for(int t=V-1;t>=(high?0:-U);--t){
        if(--j<0)j=len-1;
        r=mod(d[j]+t-A+1);
        int neg=mod(r+1);
        int cost=t<0?K-1-s[-1-t]:s[t];
        int used=0;
        append(z,&used,-4*Q,-Q+neg-D);
        for(int side=0;side<2;side++){
            int off=side?0:-Q;
            int adj=off+A-cost+(side?0:K-1-3*D);
            int rem=side?r:neg;
            int relax=high&&!side;
            for(int i=relax?n-1:0;i<n;i++){
                int bot=relax?-4*Q:a[i].lo-adj;
                int ceil=a[i].hi-adj;
                if(ceil<0)continue;
                if(bot>=Q+3*D)break;
                int left=last(bot-1,rem)+D;
                int right=last(ceil,rem);
                append(z,&used,off+left,off+right);
            }
        }
        Interval *old=a;a=z;z=old;
        n=used;
        if(n>peak)peak=n;
        top=a[n-1].hi;
        if(check){
            bound(top,t);
            if(high&&t<=b)ck(top<0);
        }
    }
    return top;
}

static void target(int p){
    int v=U-shift[p]-1;
    int r=residue(p,-U);
    v-=mod(v+1+r);
    ck(0<=v&&v<Q);
    for(int u=U-1;u>=0;--u){
        ck(v>=0&&v<Q);
        v+=s[v]-A-s[u];
        if(v<0){
            ck(u>0);
            if(u<lead)lead=u;
            return;
        }
    }
    ck(0);
}
int main(void){
    int x,period,id,zero;
    while(scanf("%d%d%d%d%d%d",&b,&x,&period,&id,&A,&zero)==6){
        ck(12<=b&&b<LIMIT&&A>=-b/4&&A<=(b+2)/3);
        D=b-1;Q=b*b*b;V=Q/2;U=Q-V;
        ck(x>0&&x<D&&x%(D&-D)==0);
        for(int i=1;i<Q;i++)s[i]=s[i/b]+i%b;
        len=0;
        int y=x;
        do{
            ck(y>=x&&len<D);
            d[len++]=y;
            y=2*y%D;
        }while(y!=x);
        int G=gcd1(len,Q);
        ck(len==period&&G==gcd1(len,b*Q)&&0<=id&&id<G);
        ck(zero==0||zero==1);
        peak=charts=0;lead=Q;
        /* A proposal only. The second pass checks the cyclic conditions. */
        for(int p=id;p<len;p+=G){
            int h=zero?0:-3*b*b;
            if(!zero)for(int k=3;k<=4;k++){
                int z=pull(p,k,-3*b*b,0)+U+1;
                if(z>h)h=z;
            }
            ck(-U<h&&h<V);
            shift[p]=h;
        }
        for(int p=id;p<len;p+=G){
            target(p);
            int end=shift[index_at(p,Q)];
            for(int k=3;k<HIGH;k++)
                ck(pull(p,k,end,1)<-U+shift[p]);
            pull(p,HIGH,end,1);
        }
        printf("%d %d %d %d %d %d %d %d %d\n",
               b,x,len,id,A,zero,charts,peak,lead);
    }
    return 0;
}
