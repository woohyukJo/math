/* Finite-word calculations, on phase groups of a stable cycle. */
#ifdef NO_HEADERS
int printf(const char *, ...);int scanf(const char *, ...);void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef long long I;
typedef unsigned int U;
enum { CAP=128, P3=CAP*CAP*CAP };
static int b,D,L,Q,len,H0,allow,delay,G,group;
static I M,B,entry[CAP];
static int phases[CAP];
static unsigned short s[P3];
static int hd[2*CAP*CAP+4],*hi=hd+CAP*CAP+1;
#define ck(x) do{if(!(x)){printf("failure %d %d %d\n",__LINE__,b,phases[0]);exit(17);}}while(0)
static I minimum(I x,I y){return x<y?x:y;}
static I maximum(I x,I y){return x>y?x:y;}
static int euclid(I x){int v=(int)(x%D);return v>=0?v:v+D;}
static int gcd1(int a,int k){return k?gcd1(k,a%k):a;}
static void setup(int base,int start,int period){
 static int prev=0;
 b=base;D=b-1;L=b*b;Q=b*L;M=(I)b*Q;B=b*M;
 ck(b>=11&&b<CAP&&0<start&&start<D&&start%(D&-D)==0);
 if(prev!=b){
   for(int i=1;i<Q;i++)s[i]=s[i/b]+i%b;
   for(int i=0;i<L;i++){hi[i]=s[i];hi[i-L]=s[i]-b;}
   prev=b;
 }
 int d=start;len=0;
 do{ck(d>=start&&len<D);phases[len++]=d;d=d*2%D;}while(d!=start);
 ck(len==period);
 G=gcd1(len,(int)M);
}
enum{HIGH=1,LOW=2,FINISH=3};
typedef struct{I x;int ok;} Result;


static I hit_clock;
static int negative;

/* A cell of b^2 inputs. The high time digits are fixed. */
static inline Result cell(I x,I t,int mode,int adj,int H){
 int q=(int)(x/Q-(x%Q<0));
 int v=(int)(x-(I)q*Q);
 I hbase=(I)q*Q;
 for(int i=0;i<L;i++){
    if(mode==HIGH){
       if(hbase+v<H)v=(int)(H-hbase)-euclid(H-hbase-v);
       if(hbase+v>=B-D)return (Result){0,0};
    }else if(mode==LOW){
       I z=minimum(t+i+allow,M-H0);
       if(t+i<=delay)z=0;
       if(hbase+v>z)v=(int)(z-hbase)-euclid(z-hbase-v);
       if(hbase+v<0)negative=1;
       if(hbase+v<=-B)return (Result){0,0};
    }else{
       if(hbase+v>=B){hit_clock=t+i;return (Result){hbase+v,1};}
       if(hbase+v<D)return (Result){0,0};
    }
    if(v<0||v>=Q){
       q+=v<0?-1:1;
       v+=v<0?Q:-Q;
       hbase=(I)q*Q;
    }
    ck(v>=0&&v<Q&&q>=-L&&q<L);
    int y=v+hi[q]+s[v];
    if(mode==HIGH){
       if(v<8*D&&q>0){
           int w=v%D-D;
           int alt=w+hi[q-1]+s[Q+w];
           if(alt>y)y=alt;
       }
    }else if(v>Q-8*D){
       int w=euclid(v-Q);
       if(hbase+Q+w<(mode==LOW?M:B)){
          int alt=Q+hi[q+1]+2*w;
          if(alt<y)y=alt;
       }
    }
    v=y+adj-s[i];
 }
 if(mode==FINISH)hit_clock=t+L;
 return (Result){hbase+v,1};
}
static inline Result segment(I x,I t,I duration,int mode,int A,int H){
 ck(t>=0&&t%L==0&&duration%L==0&&t+duration<=B);
 for(int i=(int)(t/L),last=(int)((t+duration)/L);i<last;i++){
    Result z=cell(x,(I)i*L,mode,A-s[i],H);
    if(!z.ok)return z;
    x=z.x;
    if(mode==FINISH&&x>=B)break;
 }
 return (Result){x,1};
}

static int upper_pass(int a){
 int H=6*D+(a>0?a:0);
 int V=H+(a>0?2:1)*D;
 ck(V<L&&a>=-b/4-1&&a<=D-3);
 if(a>0)ck(a+8<=D);
 for(int i=group;i<len;i+=G){
    int start=V-euclid(V+a-1-phases[i]);
    Result z=segment(start,0,M,HIGH,a,H);
    if(!z.ok||z.x>H)return 0;
 }
 return 1;
}
static int image(int A,int i,I *x){
 if(*x<=M-B||*x> -H0||euclid(*x+A-1-phases[i]))return 0;
 Result z=segment(*x,0,M,LOW,A,0);
 if(!z.ok)return 0;
 int j=(int)((i+M)%len);
 *x=minimum(z.x-M,-H0-euclid(-H0+A-1-phases[j]));
 return 1;
}
static int loop_pass(int A){
 int p=group;
 I x=-H0-euclid(-H0+A-1-phases[p]);
 for(int k=0;k<12;k++){
    I r=x;
    do{
       entry[p]=x;
       if(!image(A,p,&x))return 0;
       p=(int)((p+M)%len);
    }while(p!=group);
    if(x>=r)return 1;
 }
 return 0;
}
static int terminal(int A,int m,int boost){
 I t=B-m*M;
 ck(m>=1&&m<b-1);
 for(int i=group;i<len;i+=G){
    Result z=segment(t+entry[i],t,m*M,FINISH,A,0);
    if(!z.ok||z.x<B)return 0;
    if(z.x<B+boost){
        /* On the strongest translated comparison one last step suffices. */
        I v=B-1-z.x+boost;
        if(hit_clock>=B)return 0;
        int u=(int)(B-1-hit_clock);
        ck(0<=v&&v<D&&0<=u&&(I)u<M);
        if(2*v-A-boost-s[u/Q]-s[u%Q]>=0)return 0;
    }
 }
 return 1;
}
static int lower_pass(int A,int m,int boost){
 ck(A>=-b/4&&A<=(b+2)/3&&H0>=4*D&&H0<M&&delay>=0&&delay+allow<M-H0);
 return loop_pass(A)&&terminal(A,m,boost);
}

/* Bounds for the reverse clock before the matched high carry.
 * A whole interval is discarded only after the recovery test.
 * At a singleton the full doubling cycle can be used. */
static int peak_[P3];
static int intervals,refinements;
static int fullmax(int x){
    ck(x>=0&&x<1000000000&&x/Q<Q);
    int q=x/Q,r=x%Q;
    int y=q*Q+s[q]+peak_[r];
    if(q>0)y=(int)maximum(y,q*Q-1+s[q-1]+3*D);
    return y;
}
static int ds1(int x){
    ck(x>=0&&x<1000000000&&x/Q<Q);
    return s[x/Q]+s[x%Q];
}
static int phase_max(int x){
    int v=x+ds1(x);
    if(x>=Q&&x%Q<8*D){
        int y=x-x%Q+(x%Q)%D-D;
        if(y+ds1(y)>v)v=y+ds1(y);
    }
    return v;
}
/* Keep the exact images of early entries.  At later clocks all fresh
 * entries may share one upper bound on their common progression. */
enum { EARLY_ROWS=15, LIST_LIMIT=8*EARLY_ROWS*CAP*CAP+16 };
static int current[LIST_LIMIT],sorted[LIST_LIMIT];
/* Continue a surviving state from clock M until it re-enters the floor.
 * Keep position in a strip of width Q so that a full step uses two
 * small digit sums. Clock rows here have length b^2. */
static int returns_to_floor(I x,int a,int H){
    if(x<=H)return 1;
    int q=(int)(x/Q),v=(int)(x%Q);
    for(int row=L;row<Q;row++){
        int adj=a-s[row];
        for(int i=0;i<L;i++){
            v+=s[q]+s[v]+adj-s[i];
            if(v>=Q){
                v-=Q;
                if(++q==2*L)return 0;
            }else if(v<0){
                v+=Q;
                if(--q<0)return 1;
            }
            if(!q&&v<=H)return 1;
        }
    }
    return 0;
}
static int early_images(int a,int p,int longer){
    const int H=(6+longer)*D,V=H+D,stop=EARLY_ROWS*L;
    const int limit=(int)M*(1+longer);
    int count=0,tail=0;
    ck(stop<M&&-b/4<=a&&a<=1&&V<L);
    for(int row=0;row<L;row++){
        int adj=a-s[row];
        for(int u=0;u<L;u++){
            int t=row*L+u,delta=adj-s[u];
            if(t<stop){
                int v=t?H:V;
                ck(count+8<=LIST_LIMIT);
                for(int z=v-euclid(v-t+a-1-phases[p]);z>=0;z-=D)
                    current[count++]=z;
                if(++p==len)p=0;
            }else{
                if(t==stop)tail=H-euclid(H-t+a-1-phases[p]);
                else if(tail<H)tail=H-euclid(H-tail);
                tail=phase_max(tail)+delta;
                if(tail>=M)return 0;
            }
            int size=0;
            for(int j=0;j<count;j++){
                int x=current[j],y=x+ds1(x)+delta;
                if(y<0||(t>=stop&&y<=tail))continue;
                if(y>=limit)return 0;
                int pos=size;
                while(pos&&sorted[pos-1]<y)--pos;
                if(pos&&sorted[pos-1]==y)continue;
                for(int k=size;k>pos;k--)sorted[k]=sorted[k-1];
                sorted[pos]=y;
                ++size;
            }
            count=size;
            for(int j=0;j<size;j++)current[j]=sorted[j];
        }
    }
    if(tail>H)return 0;
    if(!longer)return !count||current[0]<=H;
    for(int j=0;j<count;j++)
        if(!returns_to_floor(current[j],a,H))return 0;
    return 1;
}
static int long_floor(int A,int p){
    int a=A-1,H=7*D,V=H+D;
    ck(-b/4<=a&&a<=1&&b>=22);
    int start=V-euclid(V+(a-1)-1-phases[p]);
    Result y=segment(start,0,M,HIGH,a-1,H);
    return y.ok&&y.x<=H&&early_images(a,p,1);
}
static int peak_floor(int A){
    int a=A-1;
    if(upper_pass(a))return 1;
    if(a< -b/4||a>1||!upper_pass(a-1))return 0;
    for(int p=group;p<len;p+=G)
        if(!early_images(a,p,0))return 0;
    return 2;
}
static int order_ok(int K,int A,int Kmin){
    refinements++;
    for(int i=0;i<len;i++){
        int p=i,v=-1;
        for(int u=K+allow-1;u>=0;u--){
            int z=K-2-2*euclid(phases[p]-u-A);
            if(v>=0){
                ck(euclid(v-u-A+1+phases[p])==0);
                int next=phase_max(v);
                if(z<next)z=next;
            }
            v=z-A-ds1(u);
            if(++p==len)p=0;
        }
        for(int j=0;j<delay&&v>=0;j++)
            v=phase_max(v)+1-Kmin-A+ds1(j);
        if(v>=0)return 0;
    }
    return 1;
}
static int range_ok(int s0,int e,int A){
    intervals++;
    int K=D*e,v=-1;
    for(int t=K+allow-1;t>=0;t--){
        int bound=v<0?0:fullmax(v);
        v=(int)maximum(bound,K-2)-A-ds1(t);
    }
    for(int j=0;j<delay&&v>=0;j++)
        v=fullmax(v)+1-s0*D-A+ds1(j);
    if(v<0)return 1;
    /* Multiples of D preserve the residue in the refined interval test. */
    if(s0==e||(allow==Q&&e<=s0+s0/4)){
        if(order_ok(K,A,s0*D))return 1;
        if(s0==e)return 0;
    }
    int mid=(s0+e)/2;
    return range_ok(s0,mid,A)&&range_ok(mid+1,e,A);
}
static int recovery(int A,int depth,int longer){
    static int made;
    if(made!=b){
        made=b;
        for(int i=1;i<Q;i++)peak_[i]=(int)maximum(peak_[i-1],i+s[i]);
    }
    ck(4<=depth&&depth<=16&&delay>=b&&delay<=5*b);
    intervals=refinements=0;
    int cap=longer?((int)M-1)/D:(Q-1)/D;
    for(int k=depth+2;k<=cap;k*=2)
        if(!range_ok(k,(int)minimum(2*k-1,cap),A))return 0;
    return 1;
}

#include "three_cells.h"

/* Role 0 certifies the floor, returning 2 for the exact initial images.
 * Role 1 checks a signed word.  Roles 2 and 3 check the recovery
 * below b^3 and b^4 respectively. Role 4 uses the longer clock window
 * of CenteredCells with orders starting at 16. Role 5 checks one
 * starting phase on an extended upper word of length b^5. Role 6
 * has a final column giving the largest coefficient also certified. */
int main(int argc,char **argv){
    ck(sizeof(int)==4&&sizeof(I)==8);
    if(argc==2&&argv[1][0]=='g')return generate_words();
    ck(argc==1);
    for(;;){
        int base,start,l,role,id,A,stop,e,j,until;
        int ct=scanf("%d%d%d%d%d%d%d%d%d",&base,&start,&l,&role,&id,&A,&stop,&e,&j);
        if(ct<0)break;
        ck(ct==9&&11<=base&&base<=127);
        setup(base,start,l);
        until=A;
        if(role==6)ck(scanf("%d",&until)==1&&A<until&&until<=(b+2)/3&&until-A<D);
        ck(0<=role&&role<=6&&id>=0&&id<(role==5?len:G)&&4<=stop&&stop<=16);
        ck(1<=e&&e<=3&&1<=j&&j<=5&&A>=-b/4&&A<=(b+2)/3);
        if(role==3)ck(b<=31);
        group=id;H0=stop*D+b/3;allow=e*L;delay=b*j;
        if(role==4){
            ck(stop==14&&e==1&&j==1);
            allow=Q;
        }
        int result;
        if(role==0)result=peak_floor(A);
        else if(role==1||role==6)result=lower_pass(A,1,until-A);
        else if(role==5)result=long_floor(A,id);
        else result=recovery(A,stop,role>=3);
        printf("%d %d %d %d %d %d %d %d %d",b,start,len,role,id,A,stop,e,j);
        if(role==6)printf(" %d",until);
        printf(" %d %d\n",G,result);
    }
    return 0;
}
