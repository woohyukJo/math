/* Terms in the word test. The search only proposes integer parameters.
 * Every successful word and numerical inequality is checked separately. */
#include "row_tests.h"

/* Check the initial negative portion of the forward comparison. */
static int early(int minus,int J,int K){
 if(K<J)return 1;
 for(int p=0;p<l;p++){
    I x=-(I)K*B;
    x+=modu(ph[p]+minus-x,D);
    for(int i=0;i<J*b&&2*x< -3*D;i++){
       if(x< -BB)return 0;
       x=step(x,i/b,i%b,minus)+D;
    }
    if(2*x< -3*D)return 0;
 }
 return 1;
}

typedef struct{int plus,minus,k,J,K,lv;} Offer;

static int choose(Prices u,int k,int lv,Offer *o){
 int low=k,high=b/6+1;
 while(high-low>1){
    int mid=(high+low)/2;
    if(run_set(1,mid,k,3,lv)>0)high=mid;
    else low=mid;
 }
 int plus=high;
 if(plus>b/6)return 0;
 low=-b/6-1;
 while(high-low>1){
    int mid=low+(high-low)/2;
    if(upper_cost(u,mid)>=plus)high=mid;
    else low=mid;
 }
 int minus=high;
 if(minus>=plus||upper_cost(u,minus)<plus)return 0;
 int center=1+mx(3,scaled(u.t*155/1000)),end=mn(b/8,b/6-minus)-k;
 for(int i=0;i<=12;i++){
    int J=center+(i%2?-(i+1)/2:i/2);
    if(J<3||J>end)continue;
    for(int K=J-1;K<=J+1;K+=2){
       if(K<3||(K>J&&b>1024))continue;
       if(word_set(0,minus,k,J,K,lv)>0&&early(minus,J,K)){
          *o=(Offer){plus,minus,k,J,K,lv};return 1;
       }
    }
 }
 return 0;
}

static int proposal(Prices u,Offer *o){
 int k=b<=1024?0:mn(l-1,b/160);
 if(choose(u,k,b<=1024?10:12,o))return 1;
 if(k>0&&choose(u,k/2,10,o))return 1;
 if(k>1&&b<8192&&choose(u,0,10,o))return 1;
 return b<=1024&&choose(u,0,2,o);
}

static Prices setup(int base,int x,int ell,int gain,int inv,int *basic,int *run0){
 ok(257<=base&&base<LIMIT&&1<=x&&x<base-1&&x%((base-1)&-(base-1))==0);
 ok(2<=ell&&ell<base-1);
 prepare(base,x,ell,12);
 for(int i=1;i<l;i++)ok(ph[i]>x);
 Prices u=statistics();
 int lambda=u.g;
 u.g=speed(lambda,0);
 for(int j=4;j<=10&&(1<<j)<b/2;j++)u.g=mx(u.g,speed(lambda,j));
 *basic=u.g;
 u.g=mx(u.g,gain);
 ok(6<=u.g&&u.g<=u.top+3);
 *run0=streak(u.g,u.top);
 u.span=inv?mn(*run0,inv):*run0;
 ok(u.span>=1);
 barriers();
 return u;
}

static void check(Prices u,Offer o,int *a,int *v){
 ok(o.k>=0&&o.k<=b/16&&o.lv>=0&&o.lv<=12);
 ok(o.k+1<=o.plus&&o.plus<=b/6&&o.plus>o.minus&&o.minus>=-b/6);
 ok(o.plus<=upper_cost(u,o.minus)&&1-o.minus<=(b+2)/3&&b-o.plus>=(b+1)/2+8);
 ok(3<=o.J&&3<=o.K&&o.K<=o.J+1&&o.J+o.k<=b/8&&o.minus+o.J+o.k<=b/6);
 ok(o.K<o.J||early(o.minus,o.J,o.K));
 *a=word_set(1,o.plus,o.k,o.J,o.K,o.lv);
 *v=word_set(0,o.minus,o.k,o.J,o.K,o.lv);
 ok(*a>0&&*v>0);
}

int main(int argc,char **argv){
 int base,x,ell,gain,inv;
 ok(sizeof(int)==4&&sizeof(V)==8);
 prices();
 if(argc==2){ok(atoi(argv[1])==1);make_fraction();}
 else ok(argc==1);
 for(;;){
    int ct=scanf("%d%d%d%d%d",&base,&x,&ell,&gain,&inv);
    if(ct<0)break;
    ok(ct==5);
    int basic,run0,a=0,v=0;
    Prices u=setup(base,x,ell,gain,inv,&basic,&run0);
    Offer o={0};
    int found=proposal(u,&o);
    V trials=evals;evals=0;
    if(found)check(u,o,&a,&v);
    printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %llu %llu\n",
           base,x,ell,basic,run0,u.g,u.span,found,o.plus,o.minus,o.k,o.J,o.K,o.lv,
           a,v,trials,evals);
    clear_all();
 }
 return 0;
}
