/* One-sided certificates on a word of b^2 clocks. See StripWord.
 * Use C11 with 32-bit int, 64-bit long long. The lookups use signed
 * integer coordinates, and no floating-point operations. */
#ifdef NO_HEADERS
int printf(const char *, ...); int scanf(const char *, ...);
void *malloc(unsigned long long); void *calloc(unsigned long long,unsigned long long);
void free(void *); void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef long long I;
typedef unsigned int U;
typedef unsigned long long V;
static int mx(int a,int b){return a>b?a:b;}
static int mn(int a,int b){return a<b?a:b;}
static I hi64(I x,I y){return x>y?x:y;}
static I lo64(I x,I y){return x<y?x:y;}
static I floorq(I x,I d){return x/d-(x%d<0);}
static I modu(I x,I d){I z=x%d;return z<0?z+d:z;}
#define ok(t) do{if(!(t)){ printf("invalid at %d\n",__LINE__); exit(9);}}while(0)
enum {MX=131072,INF=100000000,LOG=16,CH=1<<18};
static int b,D,l,N,level,ph[MX+1];
static I B,BB;
typedef struct{int x,d;} Step;
typedef struct{Step *v; unsigned short *ix; int n,sh;} Map;
typedef struct{Map t,c0,c1;} Chart;
static Chart *charts[LOG];
static Step *pool[4096], *cur;
static int used,remain;
static V evals;
static void clear_all(void){
 for(int i=0;i<used;i++)free(pool[i]);
 for(int i=0;i<LOG;i++){free(charts[i]);charts[i]=0;}
 used=remain=0;evals=0;
}
static Step *space(int len){
 if(len>remain){
   ok(len<CH&&used<4096);
   cur=pool[used++]=(Step*)malloc(CH*sizeof(Step));
   remain=CH;ok(cur);
 }
 return cur;
}
static Map done(Step *a,int n){
 ok(a==cur&&n>0&&n+1<=remain);
 a[n]=(Step){INF,0};cur+=n+1;remain-=n+1;
 Map z={a,0,n,0};return z;
}
static inline void emit(Step *a,int *n,int x,int d){
 if(*n==0||d!=a[*n-1].d){a[*n]=(Step){x,d};(*n)++;}
}
/* Tables give the displacement, not the output, on integer intervals.
 * The next map is increasing. Its breakpoints are visited in order. */
static Map compose(Map a,Map c){
 Step *z=space(a.n+c.n+2);int n=0,j=0;
 for(int i=0;i<a.n;i++){
   int x=a.v[i].x,next=a.v[i+1].x,h=a.v[i].d;
   while(j+1<c.n&&c.v[j+1].x<=x+h)j++;
   emit(z,&n,x,h+c.v[j].d);
   while(j+1<c.n&&c.v[j+1].x<next+h){
     j++;emit(z,&n,c.v[j].x-h,h+c.v[j].d);
   }
 }
 return done(z,n);
}
/* The right table is evaluated at input x+shift.
 * Its displacement relative to x includes the shift. */
static Map join(Map a,Map c,int shift,int use_max){
 Step *z=space(a.n+c.n+2);int n=0,i=0,j=0,x=-INF;
 for(;;){
   int p=a.v[i].d,q=c.v[j].d+shift;
   emit(z,&n,x,use_max?mx(p,q):mn(p,q));
   if(i+1==a.n&&j+1==c.n)break;
   x=mn(i+1==a.n?INF:a.v[i+1].x,j+1==c.n?INF:c.v[j+1].x-shift);
   if(i+1<a.n&&x==a.v[i+1].x)i++;
   if(j+1<c.n&&x==c.v[j+1].x-shift)j++;
 }
 return done(z,n);
}
static Map leaf(int initial,int den,int d){
 Step *z=space(16);
 for(int j=-5;j<=5;j++)z[5+j]=(Step){j==-5?-INF:j*den-d,initial+j};
 return done(z,11);
}
static void index_map(Map *f){
 int a=0,sz0=f->n;
 ok(sz0<=65535);
 while((8*b>>a)>sz0)++a;
 int n=(8*b>>a)+1;
 int needed=(n+3)/4;
 f->ix=(unsigned short*)space(needed);
 cur+=needed;remain-=needed;
 f->sh=a;
 int j=0;
 for(int i=0;i<n;i++){
   int x=(i<<a)-4*b;
   while(j+1<sz0&&f->v[j+1].x<=x)j++;
   f->ix[i]=(unsigned short)j;
 }
}
/* t is the free evolution, c0 and c1 are the extremal contributions
 * from all possible restarts against the specified side of a seam. */
static void prepare(int radix,int d0,int length,int lv){
 b=radix;D=b-1;B=(I)b*b;BB=B*b;l=length;
 ok(b>=2048&&b<=MX&&l<=D&&l>=2&&0<d0&&d0<D);
 level=0;
 while(level<lv && level+1<LOG && (1<<(level+1))<=b/16)level++;
 int maxsize=1<<level;
 N=l*((maxsize+l-1)/l);
 ok(N<=MX);
 ph[0]=d0;
 for(int i=0;i<N;i++)ph[i+1]=2*ph[i]%D;
 ok(ph[l]==d0&&ph[N]==d0);
 for(int i=0;i<=level;i++){
    int n=N>>i;
    charts[i]=calloc(n,sizeof(Chart));
    ok(charts[i]);
    for(int j=0;j<n;j++){
      Chart *z=&charts[i][j];
      if(!i){
        int d=ph[j];
        z->t=leaf(1-(d*2>=D),b,d);
        z->c0=compose(leaf(0,D,d),z->t);
        z->c1=compose(leaf(1,D,d),z->t);
      }else{
        Chart *a=&charts[i-1][2*j],*c=a+1;
        int h=1<<(i-1);
        z->t=compose(a->t,c->t);
        z->c0=join(compose(a->c0,c->t),c->c0,h,0);
        z->c1=join(compose(a->c1,c->t),c->c1,h,1);
      }
      if(i>0){index_map(&z->t);index_map(&z->c0);index_map(&z->c1);}
    }
 }
}
static inline int at(Map *f,int x){
 Step *v=f->v;
 ok(x>=-4*b&&x<=4*b);
 int i=f->ix[(x+4*b)>>f->sh];evals++;
 while(x>=v[i+1].x)i++;
 return x+v[i].d;
}
/* q high clock digit, u low clock digit, i current index in period */
static inline I advance(I x,int i,int e,int q,int u,int delta,int up,int H){
 Chart *T=&charts[e][i>>e];int s=1<<e;
 int k=(int)((x+B+B/2)/B)-1;
 int Qa=q+u+delta-k,d=ph[i];
 int w=(int)(((I)b*Qa+d+(I)k*B-x)/D);
 int f;
 I gap=x-(I)k*B;
 I travel=4*(I)b*s;
 if(gap>travel+(up&&k==0?28*b:0)) f=at(&T->t,w);
 else if(gap< -travel) f=at(&T->t,w-b)+b;
 else if(up){
   if(k==0){
      f=mn(at(&T->t,w),at(&T->c0,Qa-H));
   }else{
      int a=at(&T->t,w-b)+b;
      int v=mn(at(&T->t,w),at(&T->c0,Qa));
      f=mx(a,v);
   }
 }else{
   int y=mx(at(&T->t,w-b),at(&T->c1,Qa+1-b))+b;
   if(k==H)f=y;
   else f=mn(y,at(&T->t,w));
 }
 return x+(I)s*b+ph[i+s]-d-(I)D*(f-w);
}
static I clip(I x,int delta,I t,int d,I threshold,int up){
 I v=threshold-modu(threshold-t-delta-d,D);
 return up?hi64(x,v):lo64(x,v);
}
static I step(I x,int q,int u,int delta){
 I k=floorq(x,B);
 I r=x-k*B;
 return x+k+r/b+r%b+1-delta-q-u;
}

static int failure,failq;
static inline int power_level(int n,int i,int lv){
#if defined(__GNUC__) || defined(__clang__)
 return mn(lv,mn(31-__builtin_clz((U)n),i?__builtin_ctz((U)i):lv));
#else
 while(lv>0&&((1<<lv)>n||(i&((1<<lv)-1))))lv--;
 return lv;
#endif
}
static I run(int phase,int delta,int up,int budget,int lag,int lv){
 int head=phase;
 I x=(up?28:-3)*(I)D;
 x-=modu(x-delta-ph[head],D);
 int crown=lag-1;
 failure=failq=0;
 for(int q=0;q<b;q++){
   int u=0,cut=up?(q<=budget?28:25):crown;
   int tail=!up&&q>=b-(lag+1+budget);
   while(u<b){
      int d=ph[head],s=mn(b-u,N-head);
      int e=power_level(s,head,mn(lv,level));
      s=1<<e;
      I cap=up?(I)cut*D:(I)crown*B-1;
      if((up&&x<cap)||(!up&&x>cap))x=clip(x,delta,(I)q*b+u,d,cap,up);
      if(!up&&x< -B/2){failure=1;failq=q;return x;}
      if(up && (x<0||x>=BB/2)){failure=2;failq=q;return x;}
      if(tail&&x<B+2*D){failure=3;failq=q;return x;}
      while(e>0&&!up&&x-4*(I)b*s<(tail?B+2*D:-B/2)){s/=2;e--;}
      if(e>0){
        x=advance(x,head,e,q,u,delta,up,cut);
      }else{
        x=step(x,q,u,delta);
      }
      head+=s;u+=s;if(head==N)head=0;
   }
 }
 if(up&&x+budget>25*(I)D){failure=4;failq=b;}
 if(!up&&x<B+2*D){failure=5;failq=b;}
 ok(modu(x-B-delta-ph[head],D)==0);
 return x;
}

/* Size of a proved interval of shifts on the phase circle. */
static int ends[MX];
static int length(int amount){
 if(amount+1>=l)return l;
 for(int i=0;i<l;i++)ends[i]=-1;
 for(int j=0;j<=amount;j++){
    int t=(int)(((I)b*j)%l);
    ends[t]=mx(ends[t],t+amount-j);
 }
 int end=-1,streak=0,best=0;
 for(int i=0;i<2*l;i++){
    int j=i<l?i:i-l;
    if(ends[j]>=0)end=mx(end,ends[j]+i-j);
    streak=i<=end?streak+1:0;
    best=mx(best,streak);
 }
 ok(best>0);return mn(best,l);
}
static int run_set(int upper,int delta,int budget,int lag,int lv){
 int step=length(budget);
 int p=0;
 int cost=upper?delta-budget:delta+lag+1+budget;
 for(int h=0;h<l;h+=step){
    run(h,cost,upper,budget,lag,lv);p++;
    if(failure)return -p;
 }
 return p;
}
static U seed=76431;
static U draw(void){seed=seed*1664525u+1013904223u;return seed;}
static int coprime(int a,int b0){while(b0){int t=a%b0;a=b0;b0=t;}return a==1;}
static void audit(void){
 int checks=0;
 int bases[]={2048,2170,3126,4099,12289,65536,70052,131072};
 for(U a=0;a<sizeof(bases)/sizeof(*bases);a++){
    int base=bases[a],m=base-1;
    while((m&1)==0)m/=2;
    int h=2,j=1;while(h!=1){h=2*h%m;j++;}
    prepare(base,(base-1)/m,j,12);
    for(int v=0;v<4000;v++){
       int e=1+(int)(draw()%level),s=1<<e;
       int i=(int)(draw()%(N>>e))<<e;
       int q=(int)(draw()%b),u=(int)(draw()%(b-s+1));
       int up=(draw()>>31)!=0,H=up?25+(int)(draw()%2)*3:10+(int)(draw()%10);
       int delta=1+(int)(draw()%(b/6));
       int j0=(int)(draw()%(H+1));
       if(v%9==0)j0=0;
       if(v%9==1)j0=H;
       I x=(I)j0*B+(I)(draw()%(8ull*b*s))-4*(I)b*s;
       x-=modu(x-((I)q*b+u+delta+ph[i]),D);
       I cap=up?(I)H*D:(I)H*B-1;
       x=clip(x,delta,(I)q*b+u,ph[i],cap,up);
       I y=x;
       I z=advance(x,i,e,q,u,delta,up,H);
       for(int k=0;k<s;k++){
          y=clip(y,delta,(I)q*b+u+k,ph[i+k],cap,up);
          y=step(y,q,u+k,delta);
       }
       ok((z-y)%D==0&&(up?z>=y:z<=y));
       checks++;
    }
    clear_all();
 }
 printf("segment checks %d\n",checks);
}
int main(int argc,char **argv){
 ok(sizeof(I)==8&&sizeof(U)==4&&sizeof(int)==4);
 if(argc==2){audit();return 0;}
 ok(argc==1);
 for(;;){
   int base,m,a,ell,plus,minus,ku,kl,lag,lv;
   int cnt=scanf("%d%d%d%d%d%d%d%d%d%d",&base,&m,&a,&ell,&plus,&minus,&ku,&kl,&lag,&lv);
   if(cnt<0)break;
   ok(cnt==10&&base>=2048&&base<=MX&&m>=3&&m<base&&(base-1)%m==0);
   ok(a>=1&&a<m&&coprime(m,a)&&ell>=2&&ell<=m);
   ok(lv>=0&&lv<=12&&lag>=10&&lag<=base/8);
   ok(ku>=0&&kl>=0&&ku<=base/16&&kl<=base/16);
   ok(plus>=ku+1&&plus<=base/6&&minus>=-base/6&&minus<=plus);
   ok(minus+lag+1>=0&&minus+lag+1+kl<=base/6&&lag+1+kl<=base/8);
   prepare(base,((base-1)/m)*a,ell,lv);
   for(int i=1;i<l;i++)ok(ph[i]!=ph[0]);
   int nu=run_set(1,plus,ku,lag,lv),nl=0;
   if(nu>0)nl=run_set(0,minus,kl,lag,lv);
   printf("%d %d %d %d %d %d %d %llu\n",base,m,a,nu,nl,failure,failq,evals);
   clear_all();
 }
 return 0;
}
