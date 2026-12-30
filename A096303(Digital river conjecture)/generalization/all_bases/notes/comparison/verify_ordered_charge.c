/* Ordered phase and units-digit potential for the first fast coefficient.
   C99, no floating point. Compile with -O3. */
#ifdef NO_HEADERS
int printf(const char *, ...);
int scanf(const char *, ...);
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
static int relax_phase(int p,int i,int ordered,int ceiling){
    int *row=H[ordered?i:0],*dest=H[ordered?(i+1)%len:0];
    int peak=0,changed=0;
    for(int w=0;w<b;w++){
        int value=row[w];
        /* w + 1 + d + D*k = b*l+v with 0 <= v < b. */
        int l0=(w+1+c[i])/b;
        int v0=(w+1+c[i])%b;
        int m=(ceiling+SCALE-1)/SCALE;
        for(int k=-m-1;k<=6;k++){
            int v=v0-k,l=l0+k;
            if(v<0){v+=b;--l;}
            if(v>=b){v-=b;++l;}
            if(l>5||l<=-m)continue;
            int j=p+w-1-c[i]-k*D;
            long long a=(long long)l*SCALE+dest[v]-powers[OFFSET+j];
            if(a>value){
                if(a>ceiling)return -1;
                value=(int)a;
            }
        }
        if(row[w]<value){row[w]=value;changed=1;}
        peak=max(peak,value);
    }
    return peak+changed*100000000;
}

static int trial(int p,int ordered,int mlim,int *mh){
    for(int i=0;i<(ordered?len:1);i++)for(int w=0;w<b;w++)H[i][w]=0;
    int current=0;
    for(int iter=0;iter<SWEEPS;iter++){
        int changed=0;
        for(int i=len-1;i>=0;i--){
            int z=relax_phase(p,i,ordered,mlim*SCALE);
            if(z<0)return 0;
            changed|=z/100000000;
            current=max(current,z%100000000);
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
static int best(int ordered,int *bp,int *bm){
    int ans=1,m,lim=MAXM;
    *bp=*bm=0;
    while(lim>0){
        int lo=-1,hi=b/2+1;
        while(hi-lo>1){
            int p=(lo+hi)/2;
            if(trial(p,ordered,lim,&m))lo=p;
            else hi=p;
        }
        if(lo<=ans)break;
        require(trial(lo,ordered,lim,&m));
        int val=certify(lo,ordered,m);
        if(val>ans){ans=val;*bp=lo;*bm=m;}
        lim=m-1;
        if(lo<=ans+4)break;
    }
    return ans;
}
/* Columns b, least phase, period, loose bound, ordered bound, then
   p and M for each of the two choices. */
/* Read b,x,p,h for "selected" and b,x for "auto" or "details". */
static void read_cycle(int x){
    require(11<=b&&b<=BMAX&&1<=x&&x<b-1);
    base_init();
    int d=x;len=0;
    do{
        require(d>=x&&d<D&&len<D);
        c[len++]=d;d=2*d%D;
    }while(d!=x);
}
int main(int argc,char **argv){
 if(argc==2&&(argv[1][0]=='a'||argv[1][0]=='d')){
    int x,p,h;
    while(scanf("%d%d",&b,&x)==2){
        read_cycle(x);
        int g=best(1,&p,&h);
        if(argv[1][0]=='d')printf("%d %d %d %d %d %d\n",b,x,len,g,p,h);
        else printf("%d %d %d %d\n",b,x,len,g);
    }
    return 0;
 }
 if(argc==2){
    int x,p,h,m;
    while(scanf("%d%d%d%d",&b,&x,&p,&h)==4){
        read_cycle(x);
        require(0<=p&&p<=b/2&&h>=1&&h<=MAXM);
        require(trial(p,1,h,&m));
        printf("%d %d %d %d\n",b,x,len,certify(p,1,m));
    }
    return 0;
 }
 require(argc==1);
 for(b=11;b<=256;b++){
    base_init();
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
        int p=0,m=0,s=0,t=0;
        int loose=best(0,&s,&t);
        int ordered=best(1,&p,&m);
        if(loose>ordered){ordered=loose;p=s;m=t;}
        printf("%d %d %d %d %d %d %d %d %d\n",b,y,len,loose,ordered,s,t,p,m);
    }
    fflush(0);
 }
 return 0;
}
