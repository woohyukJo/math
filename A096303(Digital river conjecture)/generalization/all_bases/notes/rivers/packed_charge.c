/* Packed proposals for OrderedCharge, with the original scalar edge check.
   Each input is one radix 128..1024. The phase-independent comparison
   is omitted. Its three unused columns hold 1, 0, 0. Compile as C99. */
#ifdef NO_HEADERS
int scanf(const char *, ...);
int printf(const char *, ...);
int fflush(void *);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
enum { BMAX=1024, MAXM=9, SCALE=1000000, SWEEPS=40, OFFSET=8*BMAX };
static int b,D,c[BMAX],len;
static int stamp[BMAX], H[BMAX][BMAX];
static long long powers[24*BMAX], upper[2*BMAX];

static int max(int x,int y){return x>y?x:y;}
static void require(int c){if(!c){printf("Invalid bound\n");exit(1);}}
static void base_init(void){
    D=b-1;
    powers[OFFSET]=upper[0]=SCALE;
    for(int i=1;i<=8*b;i++)powers[OFFSET-i]=powers[OFFSET-i+1]*b/D;
    for(int i=1;i<=15*b;i++)powers[OFFSET+i]=powers[OFFSET+i-1]*D/b;
    for(int i=1;i<2*b;i++) upper[i]=(upper[i-1]*D+b-1)/b;
}

/* Propose the least offsets by upward relaxation. Failure to find
   a certificate in this search makes no assertion. */
static int P[24*BMAX],cur[BMAX],lastPeak;
/* A whole run has fixed row shift and consecutive destination digits.
   pp is nonincreasing. lastPeak bounds the current destination row. */
static inline void fill(int n,int l,int *restrict dst,const int *restrict next,const int *restrict pp) {
    if(n<=0||lastPeak+l*SCALE<=pp[n-1])return;
    int shift=l*SCALE;
    for(int j=0;j<n;j++){
        int z=shift+next[j]-pp[j];
        dst[j]=z>dst[j]?z:dst[j];
    }
}
static int update_order(int p,int i,int m){
    int *restrict row=H[i];
    const int *restrict next=H[i+1==len?0:i+1];
    for(int j=0;j<b;j++)cur[j]=0;
    for(int k=-m-1;k<=6;k++){
        int J=c[i]+1+k*D;
        int q=(J+12*b)/b-12,s=J-q*b;
        require(s>=0 && s<b && p-J>=-8*b && p-J+b<=15*b);
        const int *pp=P+OFFSET+p-J;
        if(q>-m&&q<=5)fill(b-s,q,cur,next+s,pp);
        if(q+1>-m&&q+1<=5)fill(s,q+1,cur+b-s,next,pp+b-s);
    }
    int peak=0,chg=0;
    for(int j=0;j<b;j++){
        int v=cur[j];peak=max(peak,v);chg|=v^row[j];row[j]=v;
    }
    lastPeak=peak;
    return peak+(chg!=0)*100000000;
}
static int trial(int p,int mlim,int *mh){
    require(len>=2);
    for(int i=0;i<len;i++)for(int w=0;w<b;w++)H[i][w]=0;
    int current=0;
    lastPeak=0;
    for(int iter=0;iter<SWEEPS;iter++){
        int changed=0;
        for(int i=len-1;i>=0;i--){
            int z=update_order(p,i,mlim);
            int peak=z%100000000;
            if(peak>mlim*SCALE)return 0;
            changed|=z/100000000;
            current=max(current,peak);
        }
        if(!changed)break;
        if(iter==SWEEPS-1)return 0;
    }
    int m=max(1,(current+SCALE-1)/SCALE);
    *mh=m;
    return 1;
}

/* Recompute every required edge from the defining quotient and
   remainder. No use of the search iteration count in validation. */
static int certify(int p,int ordered,int m){
    require(m>=1 && m<=MAXM && m+1<b);
    int t=m<=5?4:5;
    for(int i=0;i<len;i++){
        int *row=H[ordered?i:0],*dest=H[ordered?(i+1)%len:0];
        for(int w=0;w<b;++w){
            require(0<=row[w]&&row[w]<=m*SCALE);
            for(int k=-m-1;k<=t+1;++k){
                int jump=c[i]+1+k*D;
                int l=(w+jump+12*b)/b-12,v=w+jump-l*b;
                require(0<=v&&v<b);
                if(l<=-m||l>t)continue;
                int z=OFFSET+p+w-jump;
                require(OFFSET-8*b<=z&&z<=OFFSET+15*b);
                require((long long)l*SCALE+dest[v]-row[w]<=powers[z]);
            }
        }
    }
    int A=m+t-1,mu=b*b-A*b-4*(A+1);
    for(int d=1;d<p;d++)if(upper[d]*b*b<=(long long)mu*SCALE)return p-d+1;
    return 1;
}

/* Every reported value above 1 uses an independently certified table.
   The search itself may miss other feasible p and m. */
static int best(int *bp,int *bm){
    int ans=1,m,lim=MAXM;
    *bp=*bm=0;
    while(lim>0){
        int lo=-1,hi=b/2+1;
        while(hi-lo>1){
            int p=(lo+hi)/2;
            if(trial(p,lim,&m))lo=p;
            else hi=p;
        }
        if(lo<=ans)break;
        require(trial(lo,lim,&m));
        int val=certify(lo,1,m);
        if(val>ans){ans=val;*bp=lo;*bm=m;}
        lim=m-1;
        if(lo<=ans+4)break;
    }
    return ans;
}
/* Columns b, least phase, period, loose bound, ordered bound, then
   p and M for each of the two choices. */
int main(void){
 while(scanf("%d",&b)==1){
    require(128<=b&&b<=BMAX);
    for(int i=0;i<b;i++)stamp[i]=0;
    base_init();
    for(int i=OFFSET-8*b;i<=OFFSET+15*b;++i)P[i]=powers[i]>16*SCALE?16*SCALE:(int)powers[i];
    int step=D&-D;
    for(int y=step;y<D;y+=step){
        if(stamp[y]==b)continue;
        int d=y;
        len=0;
        do{
            c[len++]=d;
            stamp[d]=b;
            d=2*d%D;
        }while(d!=y);
        int p=0,m=0;
        int ordered=best(&p,&m);
        printf("%d %d %d 1 %d 0 0 %d %d\n",b,y,len,ordered,p,m);
    }
    fflush(0);
 }
 return 0;
}
