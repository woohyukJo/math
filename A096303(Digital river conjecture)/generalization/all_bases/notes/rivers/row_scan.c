/* Visit each nonzero stable doubling cycle in a radix interval once.
 * The endpoints are left inclusive and right exclusive. See WordEntrance. */
#include "row_tests.h"
#include "moving_rows.h"

/* Try verified integer parameters around a proposed central value.
 * Positive returns count the trial, zero means that a case remains. */
static V tests[5];
static int accepted[5];
static int attempt(Prices u,int pivot,int lag,int reserve,int lv){
 int minus=pivot-lag/2,plus;
 for(int i=0;i<4;i++){
    plus=upper_cost(u,minus);
    minus=pivot-(plus-minus+lag+1)/2;
 }
 minus=mx(minus,-b/6);
 minus+=mx(0,1-upper_cost(u,minus));
 plus=upper_cost(u,minus);
 int k=mn((plus-minus-lag-1)/2-reserve,mn(plus-1,b/64));
 k=mx(0,mn(k,l-1));
 if(plus<=minus||plus<1||plus>b/6||minus< -b/6||lag<3||
    lag+1+k>b/8||minus+lag+1+k>b/6)return 6;
 ok(plus>=k+1&&k<=b/16&&minus<=b/6&&plus>=minus+1);
 ok(b-plus>=(b+1)/2+8&&1-minus<=(b+2)/3);
 int a=run_set(1,plus,k,lag,lv),v=0;
 if(a>0)v=run_set(0,minus,k,lag,lv);
 tests[1]+=a>0?a:-a;
 tests[2]+=v>0?v:-v;
 if(a<=0||v<=0)return failure;
 tests[3]+=a;
 tests[4]+=v;
 accepted[0]=plus;accepted[1]=minus;accepted[2]=k;accepted[3]=lag;
 accepted[4]=lv;
 return 0;
}
static int solve(Prices u){
 int lag=mx(4,scaled(16*u.t/100));
 int p=scaled(u.p-405*u.t/1000)+1;
 if(l>9*b/10&&b<7000)p-=mx(1,b/650);
 int r=scaled(4000)+1;
 int f=attempt(u,p,lag,r,12);
 if(!f)return 1;
 if(f==6)return 0;
 int sign=f==4?1:-1;
 int p2=p+sign*mx(1,scaled(3000));
 f=attempt(u,p2,lag,2*r,11);
 if(!f)return 2;
 int p3=p+sign*mx(3,scaled(7400));
 f=attempt(u,p3,lag,3*r,10);
 if(!f)return 3;
 return 0;
}

static V totals[6],profiles[3];
static int all_periods;
static void check_label(int base,int startx,int length0,int trace){
 ok(257<=base&&base<LIMIT&&startx>0&&startx<base-1&&length0>=2&&length0<=base-1);
 failure=failq=0;
 b=base;D=b-1;l=length0;B=(I)b*b;BB=B*b;
 ph[0]=startx;
 for(int i=1;i<=l;i++)ph[i]=2*ph[i-1]%D;
 ok(ph[l]==startx);
 for(int i=1;i<l;i++)ok(ph[i]!=startx);
 Prices u=statistics();
 int lambda=u.g;
 ok(0<=u.p&&u.p<=SCALE&&0<=u.t&&u.t<=SCALE);
 u.g=speed(lambda,0);
 ok(u.g<=u.top+3);
 u.span=streak(u.g,u.top);
 if(all_periods&&base>=16384){
    int k=motion(u,lambda);
    if(k){
       profiles[k-1]++;
       if(trace)printf("profile %d %d %d %d\n",base,startx,l,k);
       return;
    }
 }
 prepare(base,startx,length0,12);
 barriers();
 int j=solve(u);
 tests[0]+=evals;
 if(!j)printf("left %d %d %d %d %d %d %d %d %d %d %d\n",b,startx,l,u.g,u.span,u.p,u.t,u.top,lambda,failure,failq);
 else if(trace)printf("word %d %d %d %d %d %d %d %d %d %d %d\n",
   b,startx,l,u.g,u.span,accepted[0],accepted[1],accepted[2],accepted[3],accepted[4],j);
 totals[j]++;
 clear_all();
}
int main(int argc,char **argv){
 ok(sizeof(int)==4&&sizeof(V)==8&&(argc==5||argc==6));
 all_periods=argc==6;
 if(all_periods)ok(atoi(argv[5])==1);
 int lowbase=atoi(argv[1]),highbase=atoi(argv[2]);
 int parts=atoi(argv[3]),offset=atoi(argv[4]);
 prices();
 if(all_periods)make_fraction();
 if(!lowbase){
    int v,x,t;
    while(scanf("%d%d%d",&v,&x,&t)==3)check_label(v,x,t,1);
 }else{
    ok(257<=lowbase&&lowbase<highbase&&highbase<=LIMIT);
    ok(parts>=1&&parts<=LIMIT&&0<=offset&&offset<parts);
    for(int base=lowbase+offset;base<highbase;base+=parts){
        int d=base-1,k=d&-d;
        totals[4]++;
        int cnt=0;
        for(int x=k;x<d;x+=k){
            if(seen[x]==(U)base)continue;
            int y=x,h=0;
            do{
                ok(y>0&&y<d&&y%k==0&&seen[y]!=(U)base);
                seen[y]=base;h++;
                y=2*y%d;
            }while(y!=x);
            cnt+=h;
            if(base>=2048&&h<=10){totals[5]++;if(!all_periods)continue;}
            check_label(base,x,h,0);
        }
        ok(cnt==d/k-1);
    }
 }
 printf("counts %d",offset);
 for(int i=0;i<6;i++)printf(" %llu",totals[i]);
 for(int i=0;i<5;i++)printf(" %llu",tests[i]);
 if(all_periods)for(int i=0;i<3;i++)printf(" %llu",profiles[i]);
 printf("\n");
 return 0;
}
