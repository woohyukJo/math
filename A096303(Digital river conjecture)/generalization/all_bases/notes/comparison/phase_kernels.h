/* Shared integer kernel estimates in PhaseGrid and LongPeriods. */
#ifndef PHASE_KERNELS_H
#define PHASE_KERNELS_H
#include "phase_orbits.h"
#ifdef NO_HEADERS
void *memset(void*,int,unsigned long long);
double sqrt(double);
#else
#include <math.h>
#include <string.h>
#endif
#ifndef PHASE_VMAX
#define PHASE_VMAX 232
#endif

enum {N=120,NV=PHASE_VMAX,NC=120,MAXD=128,BASE=8388608,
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
static inline S mn(S x,S y){return x<y?x:y;}
static inline S mx(S x,S y){return x>y?x:y;}
static inline S ab(S x){return x<0?-x:x;}
static inline V sq(S x){return (V)(x*x);}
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
/* Upper bound for F*max L on [x/H,y/H], with C=c*H. */
static S C;
static inline S point(S x){
    S t=ab(x);
    V a=t>=C?(V)F*H:3*t>=C?(V)F*H:3*(V)t*F*H;
    V d=t>=C?(V)t:3*t>=C?(V)C:sq(C);
    return x<0?-(S)(a/d):(S)up(a,d);
}
static inline S kernel_high(S x,S y){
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
static inline void inc(Raw *v,U k,S x,S y,V p,U den,V u,
                       V sublo,V subhi,int positive){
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
    S dif=mx(kernel_high(a+h,b+l)+kernel_high(h-b,l-a),kernel_high(a-l,b-h)+kernel_high(-b-l,-a-h));
    ck(dif>=0);
    v->a[0]+=coeff(val,k);
    v->a[1]+=coeff(dp,k);
    v->a[2]+=coeff(up((V)pi2(dif)*H,rad[k]),k);
#ifdef PHASE_PRIMITIVE
    /* Subtract the discarded temporal primitive. When x..y crosses
     * zero, charge both magnitudes on the positive side. */
    S hi=up((V)kernel_high(a,b)*H,rad[k]);
    S lo=(V)mn(-point(-a),-point(-b))*H/(rad[k]+1);
    S end=(!positive && y>0)?hi+(S)subhi:mx(hi-(S)sublo,(S)subhi-lo);
    ck(0<=end && end<=F);
    v->a[3]+=coeff(up(2*(V)end*15915495,100000000),k);
#else
    (void)sublo;(void)subhi;(void)positive;
    v->a[3]+=coeff(up(2*(V)pi2(kernel_high(a,b))*H,rad[k]),k);
#endif
}
static void prepare(U n,U p,U L,U i,U D){
    memset(kernel,0,sizeof(Raw)*n*N);
    V u=up((V)(i+1)*SCALE*(p+1),D*p);
    ck(u<=5*SCALE);
    V c1[NV+1]={0},c2[NV+1]={0};
#ifdef PHASE_PRIMITIVE
    /* .822 (v/n)^2 <= 1-omega_v <= (v/n)^2, and p/L <= P <= (p+1)/L. */
    for(U v=1;v<=n;v++){
        c1[v]=(V)822*F*v*L/(1000ull*n*n*(p+1));
        c2[v]=up((V)F*v*L,(V)n*n*p);
    }
#endif
    for(U j=1;j<N;j+=2)for(U k=j;k<N;k*=2){
        S x=(S)k*i*L;
        for(U v=1;v<=n;v++){
            S b=(S)v*D*p;
            inc(kernel+(j-1)*n+v-1,k,x-b,x-b+k*L,p,D*L,u,c1[v],c2[v],0);
            inc(kernel+j*n+v-1,k,x+b,x+b+k*L,p,D*L,u,c1[v],c2[v],1);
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

#endif
