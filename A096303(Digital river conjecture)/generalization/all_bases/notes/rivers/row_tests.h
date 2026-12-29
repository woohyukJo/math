/* The two word tests, row barriers and costs in RowBarriers and WordEntrance. */
#ifndef ROW_TESTS_H
#define ROW_TESTS_H
#define COMPOSE_PERIODS
#include "strip_segments.h"
/* Artificial rows. For upper use t=-k,...,b. For lower use t=0,...,b+k. */
static int protect(int up,int delta,I limit,int k){
 for(int p=0;p<l;p+=k+1){
    int i=p;
    int a=up?-k:0,z=up?b:b+k;
    I x=limit-modu(limit-delta-a-ph[i],D);
    for(int u=a;;u++){
       if(up){
           I h=u<=0?limit:0;
           if(x<h)x=h+modu((I)delta+u+ph[i]-h,D);
           if(x>2*B||(u>=b-k&&x>limit-D))return 0;
       }else{
           I h=u<=k?limit:B-1;
           if(x>h)x=h-modu(h-delta-u-ph[i],D);
           if(x<B/3||(u>=b&&x<limit+D))return 0;
       }
       if(u==z)break;
       x=x<B?2*x-D*(x/b)+1-delta-u:step(x,0,u,delta);
       if(++i==l)i=0;
    }
 }
 return 1;
}
static int Ucost,Lcost;
static I Ulim,Llim;
static void barriers(void){
 int h=b/90;
 Ulim=B/192;Llim=B*87/100;
 Ucost=11*b/100;
 Lcost=91*b/100;
 if(!protect(1,Ucost,Ulim,h)){
     Ucost=b/6;
     if(!protect(1,Ucost,Ulim,h))Ucost=b;
 }
 if(!protect(0,Lcost,Llim,h)){
     Lcost=83*b/100;
     if(!protect(0,Lcost,Llim,h))Lcost=-b;
 }
}
static int failure,failq;
static I run(int phase,int delta,int up,int budget,int J,int K,int lv){
 int head=phase;
 I x=(up?5:-3)*(I)D;
 x-=modu(x-delta-ph[head],D);
 int crown=K-1;
 failure=failq=0;
 for(int q=0;q<b;q++){
   if((up||q>=b/10)&& (q==b/15 || q==b/12 || q==b/10 || q==b/8 || q==b/5)){
       int j=(int)(up?-floorq(Ulim-x,B):floorq(x-Llim,B));
       if(up)j=mx(1,j);
       else j=mn(j,K-2);
       int end=up?b*91/100:mn(Lcost-delta+j+1,b-(J+1+budget));
       if(j>=0&&j<b/4&&end>q&&(!up||delta+q-j>=Ucost)){
            head=(head+(I)(end-q)*b)%N;
            I h=(I)j*B+(up?Ulim:Llim),r=(I)b*end+delta+ph[head];
            x=up?h-modu(h-r,D):h+modu(r-h,D);
            q=end;
       }
   }
   int u=0,cut=up?(q<=budget?5:4):crown;
   I guard= -B/2;
   if(!up){
       if(q>=b-budget)guard=D;
       if(q>=b-(J+1+budget)&&q<=b-J)guard=B+D;
   }
   while(u<b){
      int d=ph[head];
      I cap=up?(I)cut*D:(I)crown*B-1;
      if((up&&x<cap)||(!up&&x>cap))x=clip(x,delta,(I)q*b+u,d,cap,up);
      if(!up&&x< -B/2){failure=1;failq=q;return x;}
      if(up && (x<0||x>=BB/4)){failure=2;failq=q;return x;}
      if(!up&&x<guard){failure=3;failq=q;return x;}
      if(!head&&loops>=0&&b-u>=l){
         int i=loops,n=last_size;
         while(i>=0&&(n>b-u||n>(1<<lv)||(!up&&x-((I)7*b*n+2)/3<guard))){
             i--;n/=2;
         }
         if(i>=0){
           x=range_step(x,0,q,u,delta,up,cut,&cycles[i],n,0);
           u+=n;continue;
         }
      }
      int e=power_level(mn(b-u,N-head),head,mn(lv,level));
      int s=1<<e;
      while(e>0&&!up&&x-((I)7*b*s+2)/3<guard){s/=2;e--;}
      if(e>0){
        x=advance(x,head,e,q,u,delta,up,cut);
      }else{
        x=step(x,q,u,delta);
      }
      head+=s;u+=s;if(head==N)head=0;
   }
 }
 if(up&&x+budget>4*(I)D){failure=4;failq=b;}
 if(!up&&x<D){failure=5;failq=b;}
 ok(modu(x-B-delta-ph[head],D)==0);
 return x;
}

static int word_set(int upper,int delta,int budget,int J,int K,int lv){
 int step=length(budget);
 int p=0;
 int cost=upper?delta-budget:delta+J+budget;
 for(int h=0;h<l;h+=step){
    run(h,cost,upper,budget,J,K,lv);p++;
    if(failure)return -p;
 }
 return p;
}

static int run_set(int upper,int delta,int budget,int lag,int lv){
 return word_set(upper,delta,budget,lag+1,lag,lv);
}

#include "../comparison/directed_paths.h"

enum { LIMIT=262144, SCALE=1000000 };
static int sorted[LIMIT], low0[LIMIT], high0[LIMIT];
static U seen[LIMIT];
static int lt(const void *x,const void *y){return *(const int*)x-*(const int*)y;}
static int ceil_div(I a,I d){return (int)(a/d+(a%d>0));}
typedef struct{int g,span,p,t,top;} Prices;

static void order_list(void){
 if(l<1024){qsort(sorted,l,sizeof(int),lt);return;}
 int count[512]={0};
 for(int i=0;i<l;i++)count[sorted[i]&511]++;
 for(int i=1;i<512;i++)count[i]+=count[i-1];
 for(int i=l-1;i>=0;i--)low0[--count[sorted[i]&511]]=sorted[i];
 for(int i=0;i<512;i++)count[i]=0;
 for(int i=0;i<l;i++)count[low0[i]>>9]++;
 for(int i=1;i<512;i++)count[i]+=count[i-1];
 for(int i=l-1;i>=0;i--)sorted[--count[low0[i]>>9]]=low0[i];
}

/* The exact phase term in RewardShift. The two other quantities p,t
 * only guide the choice of the word costs. All proposals are checked. */
static Prices statistics(void){
 int ones=0,L=0;
 for(int i=0;i<l;i++){
    int x=ph[i];
    if(2*x>D)ones++;
    else L=mx(L,x);
    sorted[i]=x;
 }
 order_list();
 for(int i=1;i<l;i++)ok(sorted[i-1]<sorted[i]);
 I r=(I)D*l,mean=0;
 for(int i=0;i<=l;i++){
    int left=i?D-sorted[l-i]:0,right=i==l?D:D-sorted[l-i-1];
    if(i<l)r=lo64(r,(I)sorted[i]*l+(I)(l-1-i)*D);
    I v=(I)l*SCALE/(l-ones+i);
    mean+=v*(right-left);
 }
 r-=(I)ones*D;
 ok(0<r&&2*r<=(I)l*D);
 int lambda=(int)(r*SCALE/((I)l*D));
 I excess=hi64(0,mean-(I)D*SCALE),p=SCALE/6,t=0;
 for(int i=0;i<=l;i++){
    int left=i?D-sorted[l-i]:0,right=i==l?D:D-sorted[l-i-1];
    I slope=(I)l*SCALE/(l-ones+i)*l/(2*l-ones+i);
    if(excess<=slope*(right-left)){
        p=((I)left*SCALE+excess/slope*SCALE+(excess%slope)*SCALE/slope)/D;
        break;
    }
    excess-=slope*(right-left);
 }
 for(int i=0;i<l;i++){
    I left=i?(I)(D-sorted[l-i])*SCALE/D:0;
    I right=(I)(D-sorted[l-i-1])*SCALE/D;
    I width=lo64(right,SCALE/2)-hi64(left,p);
    if(width>0)t+=width*((I)l*SCALE/(l-ones+i)-SCALE)/SCALE;
 }
 Prices z={lambda,0,(int)p,(int)t,L};
 return z;
}

/* A reward bound X=loss*b/SCALE. Use ceil(log_2) in the
 * potential estimate in place of ceil(log). */
static int fast_line(int center,int loss){
 if(loss<0||loss>=SCALE/4)return 0;
 int m=ceil_div((I)loss*b,SCALE)+1,a=m+3;
 for(int h=1;h<m+1;h*=2)a++;
 int e=ceil_div(SCALE*((I)a*b+4*(a+1)),B);
 if(e>=SCALE/2)return 0;
 int mu=center-ceil_div((I)b*loss,D);
 int net=mu-ceil_div((I)e*SCALE,SCALE-e);
 return net<=0?0:1+(int)((I)b*net/SCALE);
}
static int speed(int lam,int bits){
 int g=6;
 if(3*l<=D){
    int p=lam-ceil_div((I)l*l*SCALE,6*(I)D*(D-l));
    g=mx(g,fast_line(p,ceil_div((I)l*SCALE,4*b)));
 }
 if(g*10>=4*b)return g;
 /* v/3.6 <= b/1.4. The angular partition remains valid.
  * Keep the angular rate and rescale the additive error. */
 U v=mn(18*b/7,262144);
 int k=bits?bits:b>=16384?8:b>=4096?7:b>=1024?6:5;
 U div=gcdx(ph[0],D);
 Direction t=path_pair(D/div,v,ph[0]/div,l,k,0).side[0];
 int loss=ceil_div((I)t.fixed*v,b);
 return mx(g,fast_line(SCALE/2-(int)t.fee+(int)t.fixed,loss));
}

/* Computational run bound, using the actual lower bound for gamma
 * throughout a consecutive string. The closing edge is handled by
 * CircularReturns even when all G groups survive. */
static int streak(int g,int L){
 int v=l;
 for(int t;(t=(int)gcdx(v,b))>1;)v/=t;
 int G=l/v;
 if(G==1)return 1;
 for(int i=0;i<G;i++){low0[i]=g;high0[i]=L+2;}
 for(int i=0,j=0;i<l;i++){
    int x=ph[i];
    if(2*x<=D+3)low0[j]=mx(low0[j],x);
    else high0[j]=mn(high0[j],2*x-D+1);
    if(++j==G)j=0;
 }
 int n=1;
 for(int i=0;i<G;i++){
    int t=0,u=g,j=i;
    while(t<mn(49,G)){
       u=mx(u,low0[j]);
       if(u>high0[j])break;
       t++;u--;if(++j==G)j=0;
    }
    ok(G<=49||t<49);
    n=mx(n,t+1);
 }
 return mn(n,mn(G,49));
}

/* The value at n is an upper bound on n log(1+n). Apply the
 * trapezoidal rule to 1/x on [1,n+1], with upward rounding. */
static int cost[LIMIT/7+2];
static void prices(void){
 const I scale=10000000000ll;
 I y=0;
 for(int i=1;i<=LIMIT/7;i++){
    if(i<32){
        /* 100 identical subdivisions in each of the first 31 cells */
        for(int j=100*i;j<100*i+100;j++)
           y+=ceil_div(scale/2,j)+ceil_div(scale/2,j+1);
    }else y+=ceil_div(scale/2,i)+ceil_div(scale/2,i+1);
    cost[i]=ceil_div(i*y,scale);
 }
}
#include "entry_fraction.h"

static int qlist[]={160,256,400,512,768,1000,1250,1600,2000,2500,3000,4000};
static int caps[]={710,773,819,840,867,880,891,900,909,916,921,929};
static int upper_cost(Prices u,int minus){
 int z=u.g-1+minus,n=0,h=b/7+1;
 while(h>n+1){
     int m=(h+n)/2;
     if(cost[m]<=z)n=m;
     else h=m;
 }
 int val=minus;
 if(n>=5){
    int a=minus+692*n/1000-1-u.span;
    val=mx(val,mn(a,60*b/100-u.top-1));
 }
 n=mn(n,b/15);
 if(use_fraction){
    int a=minus+available(n,n)-u.span-2;
    val=mx(val,mn(a,(b<10000?60:68)*b/100-u.top-1));
 }else for(int j=0;j<12&&qlist[j]<=n;j++){
    int a=minus+caps[j]*n/1000-u.span-2;
    val=mx(val,mn(a,(b<10000?60:68)*b/100-u.top-1));
 }
 return mn(b/6,val);
}
static int scaled(I value){return (int)((value*b+SCALE/2)/SCALE);}

#endif
