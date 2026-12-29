/* A finite obstruction to unit speed in one rotation orbit. C11. */
#ifdef NO_HEADERS
int printf(const char *, ...);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

enum { B=127, D=B-1, Q=B*B*B, A=-2, H=16*D, EARLY=15*B*B,
       SPACE=8192, CACHE=65536 };
static unsigned short s[Q];
static int phase[6],xs[SPACE],ys[SPACE];
#define ck(x) do{if(!(x)){printf("failed at line %d\n",__LINE__);exit(9);}}while(0)
static int mod(int x){int z=x%D;return z<0?z+D:z;}
static int f(int x){
    ck(0<=x&&x<B*Q);
    return x+s[x%Q]+s[x/Q];
}
static int upper(int x){
    int y=f(x);
    if(x>=Q){
        int v=x%Q;
        int prev=x-v+v%D-D;
        int alt=f(prev);
        if(alt>y)y=alt;
    }
    return y;
}
static int entry(int i,int t,int a){
    return H-mod(H-t+a-1-phase[i]);
}

/* The later clock blocks need only a single upper bound. */
static void below(int p){
    int x=0;
    for(int t=0;t<Q;t++){
        int fresh=entry(p,t,A-1);
        if(x<fresh)x=fresh;
        ck(mod(x-fresh)==0);
        x=upper(x)+(A-1)-s[t];
        ck(x<B*Q);
        if(++p==6)p=0;
    }
    ck(x<=H-D);
}

/* From the first Q clocks, keep exact early images and the upper
 * bound on descendants of entries at or after EARLY. */
static int initial(int p){
    int n=0,tail=0;
    for(int t=0;t<Q;t++){
        int h=entry(p,t,A),adj=A-s[t];
        if(t<EARLY){
            for(int x=h;x>=0;x-=D){ck(n<SPACE);xs[n++]=x;}
        }else{
            if(tail<h)tail=h;
            ck(mod(tail-h)==0);
            tail=upper(tail)+adj;
            ck(tail<B*Q);
        }
        int used=0;
        for(int j=0;j<n;j++){
            int y=f(xs[j])+adj;
            if(y<0||(t>=EARLY&&y<=tail))continue;
            ck(y<B*Q);
            int k=used;
            while(k&&ys[k-1]<y)--k;
            if(k&&ys[k-1]==y)continue;
            ck(used<SPACE);
            for(int u=used;u>k;--u)ys[u]=ys[u-1];
            ys[k]=y;
            used++;
        }
        n=used;
        for(int j=0;j<n;j++)xs[j]=ys[j];
        if(++p==6)p=0;
    }
    ck(tail<=H&&n==1);
    return xs[0];
}

typedef struct {int left,right,in,out,valid;} Entry;
static Entry memo[CACHE];
static int words;
static int valuation(int x){
    ck(x>0);
    int u=0;
    while(x%B==0){++u;x/=B;}
    return u;
}
static int advance(int q,int y){
    int l=valuation(q),r=valuation(q+1);
    unsigned j=((unsigned)y*10351411u ^ (unsigned)l*20351u
                 ^ (unsigned)r*32177u) % CACHE;
    Entry *v=memo+j;
    if(v->valid&&v->left==l&&v->right==r&&v->in==y)return v->out;
    int in=y;
    ++words;
    for(int i=0;i<Q;i++){
        ck(-Q<=y&&y<2*Q);
        int digit=y<0?(3+l)*D-1-s[-1-y]
                       :y<Q?s[y]:1-r*D+s[y-Q];
        y+=digit+A-s[i];
        ck(y<2*Q);
    }
    *v=(Entry){l,r,in,y-Q,1};
    return y-Q;
}

int main(void){
    ck(sizeof(int)>=4);
    for(int i=1;i<Q;i++)s[i]=s[i/B]+i%B;
    phase[0]=2;
    for(int i=1;i<6;i++)phase[i]=phase[i-1]*2%D;
    ck(phase[5]*2%D==phase[0]);
    for(int p=0;p<6;p++){
        below(p);
        int start=initial(p),y=start-Q,found=0;
        for(int q=1;q<=6*Q;q++){
            y=advance(q,y);
            if(q%Q==0&&y+Q<=H){
                printf("%d %d %d %d\n",p,start,q/Q,y+Q);
                found=1;
                break;
            }
        }
        ck(found);
    }
    printf("%d\n",words);
    return 0;
}
