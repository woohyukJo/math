/* Check individual prices and word witnesses for labels left by row_scan.c. */
#include "row_tests.h"

static int basic,run0;
static int prepare_case(int base,int x,int length0,int g,int n,int plus,int minus,int ku,int lv){
 ok(257<=base&&base<LIMIT&&1<=x&&x<base-1&&x%((base-1)&-(base-1))==0);
 ok(2<=length0&&length0<base-1&&lv>=0&&lv<=12);
 prepare(base,x,length0,12);
 for(int i=1;i<l;i++)ok(ph[i]>x);
 Prices v=statistics();
 int lambda=v.g;
 v.g=speed(lambda,0);
 for(int i=4;i<=10&&(1<<i)<b/2;i++)v.g=mx(v.g,speed(lambda,i));
 basic=v.g;
 ok(g>=6&&g<=v.top+3);
 v.g=g;v.span=streak(g,v.top);
 run0=v.span;
 ok(n>=1&&n<=run0);
 v.span=n;
 ok(ku>=0&&16*ku<=b&&plus>=ku+1&&plus<=b/6);
 ok(minus>=-b/6&&minus<plus);
 ok(plus<=upper_cost(v,minus)&&1-minus<=(b+2)/3&&b-plus>=(b+1)/2+8);
 barriers();
 int a=run_set(1,plus,ku,4,lv);
 ok(a>0);
 return a;
}

static int check_lower(int minus,int kl,int lag,int lv){
 ok(kl>=0&&kl<=b/16&&lag>=3&&lag<=b/8);
 ok(lag+1+kl<=b/8&&minus+lag+1+kl<=b/6);
 int a=run_set(0,minus,kl,lag,lv);
 ok(a>0);
 return a;
}
/* An alternate lower certificate on full phase lists. These inputs are
 * small enough to take each step. See MatchedRows. */
static int digits2[1024*1024];
static int digits3(int x){return x/(int)B+digits2[x%(int)B];}
static int reverse_cap(int price,int t,int p){
 int x=t-(int)modu((I)t-B+1+price+1+ph[p],D);
 for(int u=(int)B-1;u>=0;u--){
    if(x<B)x=(int)(B-modu(B-u+price+1+ph[p],D));
    ok(0<=x&&x<BB-D);
    x+=digits3(x)+price-digits2[u];
    ok(x<BB-D);
    if(++p==l)p=0;
 }
 return x;
}
static void forward_floor(int bound,int price,int p,int first){
 int x=bound+(int)modu((I)ph[p]+price-bound,D);
 for(int i=0;i<B;i++){
    if(first&&i<=3*b&&x>0)x=-(int)modu(-ph[p]-i-price,D);
    if(x>=BB)return;
    ok(x>(first?-BB:-B));
    if(!first&&i==B-1)ok(x>=B);
    if(x<0){
        int k=(-x+(int)B-1)/(int)B;
        int v=x+digits2[x+k*(int)B]-k;
        x=(first?mn(v+D,2*(int)modu(x,D)):v)+1-price-digits2[i];
    }else x+=digits3(x)+1-price-digits2[i];
    if(++p==l)p=0;
 }
 ok(x>=B);
}
static void separate(int price,int t,int r){
 ok(b<=1024&&B<=t&&t<BB-D&&B<r&&r<BB);
 for(int i=0;i<B;i++)digits2[i]=i/b+i%b;
 for(int i=0;i<l;i++){
    ok(reverse_cap(price,t,i)+D<=t);
    ok(reverse_cap(price-1,t,i)+1<=r);
    forward_floor(-r,price,i,1);
    forward_floor(0,price,i,0);
 }
}
int main(void){
 int base,x,length0,g,n,plus,minus,ku,kl,lag,lv,t,r;
 ok(sizeof(int)==4&&sizeof(V)==8);
 prices();
 for(;;){
    int ct=scanf("%d%d%d%d%d%d%d%d%d%d%d%d%d",&base,&x,&length0,&g,&n,&plus,&minus,&ku,&kl,&lag,&lv,&t,&r);
    if(ct<0)break;
    ok(ct==13);
    int a=prepare_case(base,x,length0,g,n,plus,minus,ku,lv);
    int v=l;
    if(lag){
        ok(t==0&&r==0);
        v=check_lower(minus,kl,lag,lv);
    }else{
        ok(kl==0);
        separate(minus,t,r);
    }
    printf("%d %d %d %d %d %d %d %llu\n",base,x,length0,basic,run0,a,v,evals);
    clear_all();
 }
 return 0;
}
