/* Integer bounds for coherent Fourier multipliers. C11 with GCC or Clang.
 * The only floating calculation is a suggested integer square root.
 * Its two defining inequalities are checked with integers before use. */
#ifdef NO_HEADERS
int printf(const char*,...);
int scanf(const char*,...);
int atoi(const char*);
void exit(int);
void *calloc(unsigned long long, unsigned long long);
double sqrt(double);
#else
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#endif
typedef unsigned int I;
typedef unsigned long long U;
typedef long long S;
typedef struct { S a,b; } Pair;
typedef struct { I a[8]; } Vec;
typedef struct { U a[8]; } Tot;
enum { HEIGHT=600000, UNIT=2000000, PRICE=16777216, GAIN=256,
       MAXK=1024, MAXD=1024, EDGE=76, LANE=8, BASE=131072 };
static const I slope4[]={0,4,8,13,19};
static int N,D,RATE,mode,C,M;
static void ck(int a){if(!a){printf("bound check failed\n");exit(3);}}
static inline U up(U a,U b){return a/b+(a%b!=0);}
static inline S min(S a,S b){return a<b?a:b;}
static inline S max(S a,S b){return a>b?a:b;}
static inline S ab(S a){return a<0?-a:a;}
static inline U sq(S x){return x*x;}
static inline U root(U a){
    U u=(U)sqrt((double)a);
    ck(u<(1ULL<<31));
    if(u*u>a)u--;
    ck(u*u<=a&&(u+1)*(u+1)>a);
    return u;
}
static inline U norm(Pair v){return root(sq(v.a)+sq(v.b))+1;}
static inline Pair sub(Pair p,Pair q){return (Pair){p.a-q.a,p.b-q.b};}
/* 1/(2 pi) lies strictly between 15915494 and 15915495 in units of 10^-8. */
static inline U scaled(U a){return up(a*15915495,100000000);}
static inline S rot(S a,int i){return a*slope4[i]*15915494LL/400000000;}
static const int X1[]={0,264,565,866,1118,1274,1331,1333,1319,1280,1220,1154,1051,920,800,744,699,664,640,623,607,574,535,508,500};
static const int H1[]={0,102,155,148,88,20,-13,-14,-21,-45,-76,-108,-150,-164,-130,-103,-76,-52,-32,-22,-23,-30,-27,-10,0};

static int cnt;
static S lo[25];
static Pair val[25],der[25];
static S den;
static void prepare(void){
    den=C*10;cnt=mode?24:2;
    for(int i=0;i<=cnt;i++){
        lo[i]=mode?(S)HEIGHT*C*i/1200:(S)HEIGHT*C*(i==2?3:i)/300;
        if(mode==1)val[i]=(Pair){X1[i],H1[i]};
        else val[i]=(Pair){i?1000:0,0};
    }
    for(int i=0;i<cnt;i++){
        Pair u=sub(val[i+1],val[i]);
        S l=lo[i+1]-lo[i];
        der[i]=(Pair){u.a*HEIGHT*UNIT/(l*den),u.b*HEIGHT*UNIT/(l*den)};
        ck(norm(der[i])<4*UNIT);
    }
}
static inline Pair linear(int i,S x){
   S a=x-lo[i],b=lo[i+1]-x,q=(a+b)*den;
   return (Pair){(a*val[i+1].a+b*val[i].a)*UNIT/q,
                 (a*val[i+1].b+b*val[i].b)*UNIT/q};
}
static inline Pair point(S x){
   if(ab(x)>=lo[cnt])return (Pair){(S)HEIGHT*UNIT/x,0};
   int i=ab(x)/lo[1];if(!mode&&i>1)i=1;
   Pair v=linear(i,ab(x));
   return x<0?(Pair){-v.a,-v.b}:v;
}
static inline U recipder(S x){return up((U)UNIT*HEIGHT*HEIGHT,sq(x));}
static inline U slope(S a,S b){
    S x=(a<=0 && b>=0)?0:min(ab(a),ab(b)),y=max(ab(a),ab(b));
    if(x>=lo[cnt])return recipder(x);
    U d=(y>=lo[cnt])?recipder(lo[cnt]):0;
    int i=x/lo[1];if(!mode&&i>1)i=1;
    for(;i<cnt&&y>=lo[i];i++)d=max(d,norm(der[i])+2);
    return d;
}
static inline U residual(S x,Pair v,Pair d,int q){
    Pair z={UNIT-x*v.a/HEIGHT-rot(d.b,q),-x*v.b/HEIGHT+rot(d.a,q)};
    return norm(z)+64;
}
/* Kernel ceilings on the closed detuning interval [a,b]/HEIGHT. */
static Vec arc(S a,S b,S kroot){
    Vec v={0};ck(0<=a&&a<=b&&b<=24LL*HEIGHT&&b-a<=HEIGHT/2);
    if(b>=lo[cnt]){
        S x=max(a,lo[cnt]);
        v.a[5]=(I)scaled(recipder(x));
        v.a[7]=(I)up(2*scaled(up((U)HEIGHT*UNIT,x))*HEIGHT,kroot);
        for(int q=0;q<5;q++)v.a[q]=(I)up((U)v.a[5]*slope4[q],4);
    }
    for(int i=0;i<cnt;i++){
        if(lo[i+1]<a||lo[i]>b)continue;
        S x=max(a,lo[i]),y=min(b,lo[i+1]);
        Pair p=linear(i,x),w=linear(i,y),d=der[i];
        U dm=norm(d)+2;
        v.a[5]=(I)max(v.a[5],scaled(dm));
        v.a[7]=(I)max(v.a[7],up(2*scaled(max(norm(p),norm(w))+2)*HEIGHT,kroot));
        U extra=up(dm*sq(y-x),4ULL*HEIGHT*HEIGHT);
        for(int q=0;q<5;q++){
            U r=max(residual(x,p,d,q),residual(y,w,d,q));
            v.a[q]=(I)max(v.a[q],r+extra);
        }
    }
    S l=kroot/2,r=l+1,x=(a+b)/2;
    U slope_sum=slope(a+l,b+r)+slope(a-r,b-l);
    U jump=norm(sub(point(x+l),point(x-l)))+4;
    jump+=up(slope_sum*(b-a+4),2*HEIGHT);
    v.a[6]=(I)up(scaled(jump)*HEIGHT,kroot);
    return v;
}
typedef struct { int size; Vec *data; U w; } Line;
static Line tab[MAXK+1];
static void make(int k){
    U s=root(k*sq(HEIGHT));
    int l=D/2+(int)up(lo[cnt]*D,s)+1;
    Vec *v=(Vec*)calloc(2*l+1,sizeof(Vec));ck(v!=0);
    U w;ck(scanf("%llu",&w)==1);
    ck(w>0&&w<=up((U)PRICE*GAIN*100000,314159ULL*k)+2);
    U p=D*RATE+D+RATE;
    ck(s>=HEIGHT);
    for(int i=0;i<=l;i++){
        S a=s*max(0,i-1)/D;
        S b=up((s+1)*(i+1)*p,(U)D*RATE*D);
        Vec q=arc(a,b,s);
        for(int t=0;t<LANE;t++){
            ck(q.a[t]<(U)10*UNIT);
            q.a[t]=(I)up(w*q.a[t],GAIN*UNIT);
        }
        v[l+i]=v[l-i]=q;
    }
    tab[k]=(Line){l,v,w};
}

static I logs[1024];
static void logarithms(void){
    for(I i=1;i<1024;i++)logs[i]=logs[i-1]+BASE/(1024+i);
}
static inline I ln_lo(I a){
    I j=31-__builtin_clz(a);
    I at=j>=10?(a>>(j-10)):(a<<(10-j));
    return 90852*j+logs[at-1024];
}
static inline I ratio(I a,I b){return a>b?ln_lo(a)-ln_lo(b)+1450:0;}
typedef struct { U der,jump,end; } Tail;
static inline void side(Tail *z,int v,int inc,S edge,S lim,int j,int d,int k){
    U p=(U)D*j;
    S floor=(S)tab[k].size*j;
    S a=(S)v*d*inc-edge*j;
    U m=(U)UNIT*p*p;
    if(a<floor){
        int count=(int)up(floor-a,d);
        int t=-v*inc;
        int size=count-(0<=t&&t<count);
        z->der+=size*up(m,k*sq(floor));
        z->jump+=size*up(4*m,k*(4*sq(floor)-sq(p)));
        z->end+=size*up(UNIT*p,k*floor);
        v+=inc*count;a+=(S)count*d;
    }
    if(!v){v+=inc;a+=d;}
    for(int i=0;i<2;i++){
        z->der+=up(m,k*sq(a));
        z->jump+=up(4*m,k*(4*sq(a)-sq(p)));
        z->end+=up(UNIT*p,k*a);
        v+=inc;a+=d;
        if(!v){v+=inc;a+=d;}
    }
    U y=2*a-d;
    ck(y>p && y+p<(1u<<28) && lim<(1<<28));
    z->der+=up(2*m,k*(U)d*y);
    z->jump+=up(UNIT*p*ratio((I)(y+p),(I)(y-p)),(U)k*d*BASE);
    z->end+=up(UNIT*p*(ratio((I)lim,(I)(a-d))+BASE/2),(U)k*d*BASE);
}
static inline void tails(Tot *z,int h,int j,int d,int k){
    const Line *t=tab+k;
    int l=t->size, mn=h*D/16,mx=(h+1)*D/16;
    int a=(mx-1-l)*j;
    int left=(a<0?a/d:(a+d-1)/d)-1;
    int right=((mn+l+1)*j+d-1)/d;
    Tail v={0};
    S lim=up((U)M*D,k/j)+(S)mx*j;
    side(&v,right,1,mx,lim,j,d,k);
    side(&v,left,-1,-mn,lim,j,d,k);
    ck(v.der<(1ULL<<34)&&v.jump<(1ULL<<34)&&v.end<(1ULL<<34));
    U w=t->w;
    U x=up(w*scaled(v.der),GAIN*UNIT);
    for(int q=0;q<5;q++)z->a[q]+=up(x*slope4[q],4);
    z->a[5]+=x;
    z->a[6]+=up(w*scaled(v.jump),GAIN*UNIT);
    z->a[7]+=up(2*w*scaled(v.end),GAIN*UNIT);
}
static Vec sums[32][MAXD*5];
static Tot extra[32][EDGE];
static U out[32][48][EDGE][LANE];
static inline void wave(Vec *restrict z,const Vec *restrict v,int len){
    for(int t=0;t<len;t++)for(int q=0;q<LANE;q++)z[t].a[q]+=v[t].a[q];
}
/* Verify the total possible sum before the unchecked vector loop. */
static void range(int g) {
    Tot top={0};
    for(int j=1;j<=N/g;j++){
        Line t=tab[g*j];Vec v={0};
        for(int l=0;l<=t.size;l++)for(int q=0;q<LANE;q++)
            v.a[q]=(I)max(v.a[q],t.data[l].a[q]);
        U n=up((2*t.size+1)*j,D);
        for(int q=0;q<LANE;q++)top.a[q]+=n*v.a[q];
    }
    for(int q=0;q<LANE;q++)ck(top.a[q]<(1ULL<<32));
}
static void subsets(int nmask,int end,int count){
    for(int p=1;p<nmask;p*=2)for(int h=0;h<nmask;h++)if(h&p){
        wave(sums[h],sums[h-p],end);
        for(int t=0;t<count;t++)for(int q=0;q<LANE;q++)extra[h][t].a[q]+=extra[h-p][t].a[q];
    }
}
static void masks(void){
    for(int n=1;n<=32;n*=2)for(int i=0;i<n;i++){
        for(int h=0;h<n;h++)for(int q=0;q<LANE;q++){
            sums[h][0].a[q]=(i==h?q+1:0);
            extra[h][0].a[q]=(i==h?q+2:0);
        }
        subsets(n,1,1);
        for(int h=0;h<n;h++)for(int q=0;q<LANE;q++){
            ck(sums[n-1-h][0].a[q]==(I)((i&h)?0:q+1));
            ck(extra[n-1-h][0].a[q]==(U)((i&h)?0:q+2));
        }
    }
}

static int grids(int g,int mask,int low,int high,int stop){
   int end=EDGE*D/16;
   for(int j=1;j<=N/g;j++)make(j*g);
   range(g);
   U G=root((U)g<<40)+1;
   int bits[8]={3,5,7,11,13,17,19,23};
   for(int d=D,idx=0;d<D*stop;idx++){
        int hi=(d*(RATE+1)+RATE-1)/RATE;
        if(idx<low || idx>=high){d=hi;continue;}
        for(int a=0;a<mask;a++){
          for(int t=0;t<end;t++)sums[a][t]=(Vec){0};
          for(int t=0;t<EDGE;t++)extra[a][t]=(Tot){0};
        }
        for(int j=1;j<=N/g;j++){
            int k=g*j,mt=0;
            for(int p=0;(1<<p)<mask;p++)if(j%bits[p]==0)mt+=1<<p;
            int l=tab[k].size;
            Vec *v=tab[k].data,*r=sums[mt];
            /* -l <= floor(vd/j) <= end-1+l */
            int h=-l*j/d;
            int next=((end+l)*j+d-1)/d;
            for(;h<next;h++)if(h){
                int m=h<0?-((-h*d+j-1)/j):h*d/j;
                int left=m-l>0?m-l:0,right=m+l+1<end?m+l+1:end;
                wave(r+left,v+(left-m+l),right-left);
            }
            for(int h=0;h<EDGE;h++)tails(extra[mt]+h,h,j,d,k);
        }
        subsets(mask,end,EDGE);
        int bin=hi/D;
        if(bin>=stop)bin=stop-1;
        for(int a=0;a<mask;a++){
            int id=mask-1-a;
            for(int t=0;t<EDGE;t++){
                Vec x={0};
                for(int u=t*D/16;u<(t+1)*D/16;u++)for(int q=0;q<LANE;q++){
                    I m=sums[a][u].a[q];
                    x.a[q]=x.a[q]>m?x.a[q]:m;
                }
                for(int q=0;q<LANE;q++){
                    U u=x.a[q]+extra[a][t].a[q];
                    ck(u<(1ULL<<38));
                    u=up(u*hi,D);
                    ck(u<(1ULL<<37));
                    U val=up(up(u*G,1ULL<<20)*1000000,PRICE);
                    if(val>out[id][bin][t][q])out[id][bin][t][q]=val;
                }
            }
        }
        d=hi;
   }
   return 0;
}

int main(int argc,char **argv){
   ck(sizeof(U)==8 && sizeof(S)==8 && sizeof(I)==4);
   masks();
   if(argc==1){printf("1365 masks passed\n");return 0;}
   ck(argc==11);
   D=atoi(argv[1]);RATE=atoi(argv[2]);N=atoi(argv[3]);mode=atoi(argv[4]);
   C=atoi(argv[5]);M=atoi(argv[6]);
   int g=atoi(argv[7]),mask=atoi(argv[8]),low=atoi(argv[9]),high=atoi(argv[10]);
   int stop=48;
   ck(D==1024&&RATE==256&&N==832);
   ck(((!mode&&(C==155||C==183))||(mode==1&&C==208))&&M==3500);
   ck(1<=g&&g<=N&&1<=mask&&mask<=32&&!(mask&(mask-1)));
   ck(low>=0&&low<high);
   logarithms();prepare();grids(g,mask,low,high,stop);
   for(int a=0;a<mask;a++)for(int r=1;r<stop;r++){
      if(!out[a][r][0][5])continue;
      for(int t=0;t<EDGE;t++){
         printf("%d %d %d",a,r,t);
         for(int q=0;q<LANE;q++)printf(" %llu",out[a][r][t][q]);
         printf("\n");
      }
   }
   return 0;
}
