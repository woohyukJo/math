#include "strip_segments.h"
static int failure,failq;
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
