/* PhaseEnergy and PhaseGrid. C11. Rebuild with verify_phase_energy.py.
 * The square root supplied by libm is used only as an initial guess.
 * All comparisons and all upper roundings are integer operations. */
#ifdef NO_HEADERS
int printf(const char*,...);
int scanf(const char*,...);
int atoi(const char*);
void exit(int);
void *calloc(unsigned long long, unsigned long long);
void *memset(void*,int,unsigned long long);
void qsort(void*,unsigned long long,unsigned long long,int(*)(const void*,const void*));
double sqrt(double);
#else
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#endif
typedef unsigned int U;
typedef unsigned long long V;
typedef long long S;
typedef struct{U m,phi,ell,c,r[12],L[12];} Mod;
static U *sieve;
static U gcdx(U a,U b){while(b){U t=a%b;a=b;b=t;}return a;}
static U power(U a,U b,U m){
 U y=1;
 while(b){if(b&1)y=(V)a*y%m;a=(V)a*a%m;b>>=1;}
 return y;
}
static void start(U n){
 sieve=calloc(n+1,sizeof(U));if(!sieve)exit(9);
 for(U i=2;i<=n;i++)if(!sieve[i]){
   for(U j=i;j<=n;j+=i)if(!sieve[j])sieve[j]=i;
 }
}
static U order2(U m,U phi){
 U h=phi;
 for(U x=phi;x>1;){
   U p=sieve[x];
   do{x/=p;}while(x%p==0);
   while(h%p==0&&power(2,h/p,m)==1)h/=p;
 }
 return h;
}
static Mod init(U m){
 Mod out={m,1,1,0};
 while(m>1){
   U i=out.c++,p=sieve[m],q=1;if(i>=12)exit(9);
   do{q*=p;m/=p;}while(m%p==0);
   out.L[i]=q;
   U phi=q-q/p;
   out.phi*=phi;
   out.r[i]=order2(q,phi);
   out.ell=out.ell/gcdx(out.ell,out.r[i])*out.r[i];
 }
 return out;
}
/* Reduce the orbit identifier to small local quotients. The mixed
 * radix code is injective on their tuples. */
static U orbit_code(const Mod *M,U a) {
 U s=1,R[12],b[12];
 for(U i=0;i<M->c;i++){
   U o=1;
   for(U j=0;j<M->c;j++)if(i!=j)o=o/gcdx(o,M->r[j])*M->r[j];
   U d=gcdx(o,M->r[i]);
   s=s/gcdx(s,d)*d;
   U j=M->r[i]/d;
   b[i]=power(2,j,M->L[i]);
   R[i]=power(a,j,M->L[i]);
 }
 if(s>M->phi/M->ell)exit(4);
 U code=M->m;
 for(U j=0;j<s;j++){
   U c=0;
   for(U i=0;i<M->c;i++){
      c=c*M->L[i]+R[i];
      R[i]=(V)R[i]*b[i]%M->L[i];
   }
   if(c<code)code=c;
 }
 return code;
}

enum {N=120,NV=232,NC=120,MAXD=128,BASE=8388608,
      SPAN=262144,H=300000,F=2000000,UNIT=33554432,STAT=524288,
      SCALE=1000000,ROWS=3*40,WIDTH=(465*MAXD+99)/100};
typedef unsigned char Byte;
typedef struct {U a[4];} Raw;
typedef struct {V a[4];} Sum;
typedef struct {U m,ell,t,h,bin,row;Byte cls[N],rh[N];} Case;
typedef struct {U count,first,last,static_max[7];Raw angle[WIDTH];} Report;
static Raw kernel[N*NV];
static Report out[ROWS];
static U wt[N],cs[N],ca[N],cd[N],rad[N];
static inline void ck(int ok){if(!ok)exit(7);}
static inline S mn(S x,S y){return x<y?x:y;}
static inline S mx(S x,S y){return x>y?x:y;}
static inline S ab(S x){return x<0?-x:x;}
static inline V sq(S x){return (V)(x*x);}
static inline V up(V n,V d){return n/d+(n%d!=0);}
static inline U root(V x){
    V r=(V)sqrt((double)x);
    ck(r<(1ULL<<31));
    if(r*r>x)r--;
    ck(r*r<=x && x<(r+1)*(r+1));
    return (U)r;
}
static void input(void){
    V w=0;
    for(int k=1;k<N;k++){
        ck(scanf("%u%u%u%u",&wt[k],&cs[k],&ca[k],&cd[k])==4);
        /* wt in 2^31. Remaining weights in STAT. */
        ck(wt[k]<1000000000U && cs[k]<=550000 && ca[k]<=100000 && cd[k]<=10000);
        w+=wt[k];
        rad[k]=root((V)k*H*H);
    }
    ck(w<18ULL*(1ULL<<31)/10);
}
/* The index pair 2j,2j+1 represents +(2j+1) and -(2j+1). */
static void classify(Case *a,Mod M){
    a->m=M.m;a->ell=M.ell;a->t=M.phi/M.ell;a->h=0;
    ck(a->t>=2 && a->t<40);
    U codes[N];
    for(U g=1;g<N;g+=2)if(M.m%g==0){
        Mod R=g==1?M:init(M.m/g);
        U s=0,r=M.ell/R.ell;
        ck(r>0 && r<=g && r*R.ell==M.ell);
        for(U k=1;g*k<N;k+=2)if(gcdx(k,R.m)==1){
            for(U h=0;h<2;h++){
                U code=orbit_code(&R,h?R.m-k:k),j=0;
                while(j<s && codes[j]!=code)j++;
                if(j==s)codes[s++]=code;
                ck(a->h+j<NC);
                a->cls[g*k-1+h]=(Byte)(a->h+j);
                a->rh[g*k-1+h]=(Byte)r;
            }
        }
        a->h+=s;
    }
    ck(a->h<=NC);
}
/* First three norms: derivative, mean and one-sided bias.
 * Next two norms: endpoint tail, without and with the period ratio.
 * Last norm: square mean of the derivative. */
static U mean_norms(Case *a,U *stat){
    U w[NC][4]={0},r[NC]={0};V ss[NC]={0},v[7]={0};
    for(U k=1;k<N;k++){
        U j=k;
        while(!(j&1))j/=2;
        for(U x=j-1;x<=j;x++){
            U c=a->cls[x];
            ck(a->rh[x]>0 && c<a->h && (!r[c]||r[c]==a->rh[x]));
            r[c]=a->rh[x];
            w[c][0]+=cs[k];w[c][1]+=ca[k];w[c][2]+=cd[k];
            w[c][3]+=up(wt[k],4096);
            ss[c]+=sq(cs[k]);
        }
    }
    for(U c=0;c<a->h;c++){
        ck(r[c]>0);
        for(U j=0;j<3;j++)v[j]+=r[c]*sq(w[c][j]);
        v[3]+=sq(w[c][3]);v[4]+=r[c]*sq(w[c][3]);
        v[5]=mx(v[5],r[c]*ss[c]);
    }
    for(U j=0;j<6;j++)stat[j]=root(v[j])+1;
    stat[6]=a->t;
    return stat[0];
}
/* Upper bound for F*max L on [x/H,y/H], with c=1.80. */
static S C;
static inline S point(S x){
    S t=ab(x);
    V a=t>=C?(V)F*H:3*t>=C?(V)F*H:3*(V)t*F*H;
    V d=t>=C?(V)t:3*t>=C?(V)C:sq(C);
    return x<0?-(S)(a/d):(S)up(a,d);
}
static inline S high(S x,S y){
    if(x<=C&&3*y>=C)return (S)up((V)F*H,C);
    return mx(point(x),point(y));
}
static inline U pi2(V x){return (U)up(x*15915495,100000000);}
static inline U coeff(V x,int k){
    ck(x<=3*F/2);
    return (U)up(wt[k]*x,(V)F*64);
}
/* Four kernels R,D,Z,J. The inputs x/den,y/den before rescaling
 * bound k times the common rescaled slope minus the signed frequency. */
static inline void inc(Raw *v,U k,S x,S y,V p,U den,V u){
    S a=(x<=0 && y>=0)?0:mn(ab(x),ab(y)),b=mx(ab(x),ab(y));
    /* Scale only the upper detuning endpoint by P/P_min. */
    V scale=(V)H*H;
    a=(V)a*scale/((V)den*(rad[k]+1));
    b=up(up((V)b*scale,(V)den*rad[k])*(p+1),p);
    S d=(3*a<=C)?up(3*scale*F,sq(C)):b>=C?up(scale*F,sq(mx(a,C))):0;
    S f=(3*a<=C)?F-(3*(V)F*sq(a))/sq(C):a<C?F-(V)F*a/C:0;
    U dp=pi2(d);
    /* At a flat part next to the reciprocal part f and dp need not coexist. */
    U val;
    if(3*a>C && a<C)val=(U)mx(f,up(u*dp,SCALE));
    else val=root(sq(f)+sq(up(u*dp,SCALE)))+1;
    U h=rad[k]/2,l=h+1;
    S dif=mx(high(a+h,b+l)+high(h-b,l-a),high(a-l,b-h)+high(-b-l,-a-h));
    ck(dif>=0);
    v->a[0]+=coeff(val,k);
    v->a[1]+=coeff(dp,k);
    v->a[2]+=coeff(up((V)pi2(dif)*H,rad[k]),k);
    v->a[3]+=coeff(up(2*(V)pi2(high(a,b))*H,rad[k]),k);
}
static void prepare(U n,U p,U L,U i,U D){
    memset(kernel,0,sizeof(Raw)*n*N);
    V u=up((V)(i+1)*SCALE*(p+1),D*p);
    ck(u<=5*SCALE);
    for(U j=1;j<N;j+=2)for(U k=j;k<N;k*=2){
        S x=(S)k*i*L;
        for(U v=1;v<=n;v++){
            S b=(S)v*D*p;
            inc(kernel+(j-1)*n+v-1,k,x-b,x-b+k*L,p,D*L,u);
            inc(kernel+j*n+v-1,k,x+b,x+b+k*L,p,D*L,u);
        }
    }
}

/* Each occupied orbit contributes only when its ratio divides v.
 * Accumulate frequency by frequency, squaring after combining the
 * signed spatial indices belonging to the same orbit. */
static Raw mat[NV*NC];
static void measure(Case *a,int n,U p,U L,U bin){
    U mult[NC]={0};
    memset(mat,0,(V)n*a->h*sizeof(Raw));
    for(int j=0;j<N;j++){
        U h=a->cls[j];
        mult[h]=a->rh[j];
        Raw *s=mat+h*n,*v=kernel+j*n;
        for(int i=0;i<n;i++)for(int t=0;t<4;t++)s[i].a[t]+=v[i].a[t];
    }
    Sum sum[NV]={0};
    for(U c=0;c<a->h;c++){
        int r=mult[c];
        ck(r>=1 && r<N);
        Raw *s=mat+c*n;
        if(r==1){
           for(int i=0;i<n;i++)for(int t=0;t<4;t++)sum[i].a[t]+=sq(s[i].a[t]);
        }else{
           for(int i=r-1;i<n;i+=r)for(int t=0;t<4;t++)sum[i].a[t]+=r*sq(s[i].a[t]);
        }
    }
    V ac[4]={0};
    for(int i=0;i<n;i++)for(int t=0;t<4;t++)ac[t]+=root(sum[i].a[t])+1;
    Raw *z=&out[a->row].angle[bin];
    for(int t=0;t<4;t++){
        V h=up(ac[t]*(p+1),L);
        ck(h<(1ULL<<42));
        V y=up(h*SCALE,UNIT);
        ck(y<(1ULL<<32));
        if(z->a[t]<y)z->a[t]=(U)y;
    }
}
static int cmp(const void *x,const void *y){
    const Case *a=x,*b=y;
    if(a->row!=b->row)return (int)a->row-(int)b->row;
    return (int)a->bin-(int)b->bin;
}
static U stride[3]={16,32,64};
static U ratio[3]={16,32,128};
/* Cross-check on complete doublings, independent of the orbit key. */
static U exhaustive(Mod md){
    U m=md.m,n=0;
    int lab[N];
    Case a={0};
    for(int j=0;j<N;j++)lab[j]=-1;
    classify(&a,md);
    for(U i=0;i<N;i++)if(lab[i]<0){
        U j=(i&1)?m-i:i+1,k=j,period=0;
        do{
            if(k<N && k%2)lab[k-1]=n;
            if(m-k<N && (m-k)%2)lab[m-k]=n;
            k=k*2%m;
            period++;
        }while(k!=j);
        ck(period*a.rh[i]==md.ell);
        n++;
    }
    ck(n==a.h);
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        ck((lab[i]==lab[j])==(a.cls[i]==a.cls[j]));
        if(lab[i]==lab[j])ck(a.rh[i]==a.rh[j]);
    }
    return n;
}
static void audit(void){
    start(12582912U);
    U n=0,sets=0;
    for(U m=241;m<=4095;m+=2){
        Mod md=init(m);
        U q=1,t=0;
        do{q=q*2%m;t++;}while(q!=1);
        ck(md.ell==t);
        if(md.phi/t>=2 && md.phi/t<40){
            sets+=exhaustive(md);
            n++;
        }
    }
    U list[]={8403331,8478409,8470261,8514769,8448059,8491561,8572061,8403937,
              8495653,8523841,10495117,11264289,8622507,8767893,10485759};
    for(U i=0;i<sizeof(list)/sizeof(*list);i++){
        Mod md=init(list[i]);
        if(3*md.ell<md.m+1 && 40*md.ell>md.m+1){
            sets+=exhaustive(md);n++;
        }
    }
    printf("checked %u moduli and %u classes\n",n,sets);
}
int main(int argc,char **argv){
    ck(sizeof(V)==8 && sizeof(U)==4 && sizeof(S)==8);
    if(argc==1){audit();return 0;}
    ck(argc==2);
    int task=atoi(argv[1]);ck(task>=0 && task<16);
    U begin=BASE+task*SPAN,end=begin+SPAN;
    /* m=b-1. All even b in this half-open interval occur once. */
    C=540000;
    input();
    start(end);
    Case *a=calloc(SPAN/2,sizeof(Case));ck(a!=0);
    U size=0;
    for(U m=begin-1;m<end-1;m+=2){
        Mod M=init(m);
        if(3*M.ell>=m+1 || 40*M.ell<=m+1)continue;
        Case *r=a+size++;
        classify(r,M);
        U stat[7];
        U strength=mean_norms(r,stat),group=(m+1)/M.ell;
        U level=strength>=108*STAT?2:strength>=94*STAT?1:0;
        r->bin=(U)((V)(m+1)*ratio[level]/M.ell);
        r->row=40*level+group;
        Report *w=out+r->row;
        if(!w->count)w->first=m;
        w->last=m;w->count++;
        for(U j=0;j<7;j++)w->static_max[j]=(U)mx(w->static_max[j],stat[j]);
    }
    qsort(a,size,sizeof(Case),cmp);
    for(U i=0,j=0;i<size;i=j){
        for(j=i+1;j<size && a[i].row==a[j].row && a[i].bin==a[j].bin;j++){}
        U p=a[i].bin,t=a[i].row/40,D=stride[t],L=ratio[t],n=(U)up(680*L,p);
        ck(n<=NV && 3*L<=p && p<40*L && D<=MAXD && L<=256);
        for(U s=0;s<(465*D+99)/100;s++){
            prepare(n,p,L,s,D);
            for(U h=i;h<j;h++)measure(a+h,n,p,L,s);
        }
    }
    printf("%d %u\n",task,size);
    for(U j=0;j<ROWS;j++){
        Report *w=out+j;
        if(!w->count)continue;
        U D=stride[j/40],L=ratio[j/40];
        printf("%u %u %u %u %u %u",j,D,L,w->count,w->first,w->last);
        for(U k=0;k<7;k++)printf(" %u",w->static_max[k]);
        for(U s=0;s<(465*D+99)/100;s++)for(U k=0;k<4;k++)printf(" %u",w->angle[s].a[k]);
        printf("\n");
    }
    return 0;
}
