/* Common tests for 2^18 <= b < 2^23. See BandEntrance.md.
 * The scale of prices and velocities is one million. */
#ifndef BAND_BOUND_H
#define BAND_BOUND_H
#include "poisson_bound.h"
#include "mean_bound.h"

enum {BAND_BASE=262144, BAND_TAIL=4194304, BAND_END=8388608, BAND_CAP=1536};
typedef struct {U r2,r3,tau;} Launch;
typedef struct {U width,slack[9];} Drop;
typedef struct {U b,B,e,N,ell;} Band;
static Launch band_launch[5][9];
static Drop band_drop[116];
static U band_w[32],band_real[32];

static void band_input(void){
    for(U k=1;k<32;k+=2)
        ck(scanf("%u%u",&band_w[k],&band_real[k])==2);
    for(U i=0;i<5;i++)for(U k=3;k<=8;k++){
        Launch *r=&band_launch[i][k];
        ck(scanf("%u%u%u",&r->r2,&r->r3,&r->tau)==3);
        ck(r->r2<r->r3 && r->r3<r->tau && r->tau<2500);
    }
    for(U i=0;i<=115;i++){
        Drop *d=&band_drop[i];
        ck(scanf("%u",&d->width)==1 && d->width<=181000);
        for(U k=3;k<=8;k++)
            ck(scanf("%u",&d->slack[k])==1 && d->slack[k]<200000);
    }
}

static Band band_data(U b,U ell){
    ck(b>=BAND_BASE && b<BAND_END && ell<b);
    U e=0,B=BAND_BASE;
    while(2*B<=b){B*=2;e++;}
    U h=e+19,k=h/2-1;
    U n=k*h-k*(k+1)/2+11*h; /* CircularReturns (2) */
    U remaining=ell,g=1;
    for(U r=gcdx(remaining,b);r>1;r=gcdx(remaining,b)){
        g*=r;remaining/=r;
    }
    Band out={b,B,e,g<n?g:n,ell};
    return out;
}

/* Test an affine speed bound and a width with slope one. If bend>0
 * the additional lower bound max(0,(nu+1)t-bend) is available.
 * At the rounded breakpoint we use the unsupplemented line. */
static int band_weight(Band v,V W,S G,U nu3,U last,U bend){
    if(G<=0)return 0;
    const U wide[5]={930000,945000,956000,964000,970000};
    for(U a=0;a<3;a++){
        V sigma=a==2?wide[v.e]:a?810000+30000*v.e:900000+15000*v.e;
        V q=a==2?17*v.B/512:v.B/(a?256:64);
        V mid=bend?up(3*bend,nu3+3):0;
        int valid=1;
        for(U j=0;j<3;j++){
            if(j==1 && (!mid||mid>=last))continue;
            V t=j==0?0:(j==1?mid:last);
            V x=W+t,price=up(sigma*q,v.b);
            if(x<price)x=price;
            if(17*x>sigma){valid=0;break;}
            V g=(V)G+nu3*t/3;
            if(j==2 && bend && (nu3+3)*t/3>bend)
                g+=(nu3+3)*t/3-bend;
            V logn=po_log(sigma+(V)v.b*x,sigma);
            if(logn>12920000 || g*sigma<=x*logn){valid=0;break;}
        }
        if(valid)return 1;
    }
    return 0;
}

/* Direct empirical profile with a full period, covering all three
 * retained digits. d can be global on m or measured on one orbit. */
static int band_period(Band v,V d){
    const V Q=PO_PRICE;
    if(192*v.ell>v.b || d>=437500)return 0;
    const U r2[5]={26,27,28,29,70},r3[5]={184,200,218,235,405};
    V scale=v.e==4?v.B:v.b; /* ReturnGrowth uses 1/b below 2^22. */
    V b=v.b;
    V eta=up(2360000ull*v.ell+60*Q,b);
    V W=up(Q*r3[v.e],scale)+2*eta+up(Q*(v.N+100),b);
    V loss=eta+up(Q*(r2[v.e]+2*r3[v.e]),scale)+up(100*Q,b);
    V base=437500-d;
    S G=(S)base-(S)loss-(S)up(550000ull*v.ell+30*Q,b);
    if(band_weight(v,W,G,24,20112,0))return 1;
    if(448*v.ell>b)return 0;
    loss+=up(1830000ull*v.ell+35*Q,b);
    V large=base>140000?base:140000;
    return band_weight(v,W,(S)large-(S)loss,24,20112,(U)large)
        && band_weight(v,W,(S)base-(S)loss,33,11667,(U)base);
}

/* PrimitiveReward with h=1/K, u=2/R, t0=1/(2R), R=floor(sqrt b).
 * X and the square penalty both include the cofactor gain. */
static V band_fast(Band v,U f){
    const V Q=PO_PRICE,pi=3141590;
    V b=v.b,R=po_floor_root(b),K=4*po_floor_root(R);
    V inv=po_sqrt(up(Q,f));
    V W=po_div(1500000+po_log(K*Q,pi),pi);
    V L=1500000;
    if(R*v.ell*Q>=2*pi*b)L+=po_log(po_div(R*v.ell,2*b),pi);
    V X=up(4*Q,3*R)+up(2*po_mul(po_mul(W,po_div(L,pi)),inv),R);
    V pen=up(1112000ull,R*f);
    X+=up(pen*v.ell,b);
    ck(X<=21000);
    V cost=up(Q,K)+pen+po_mul(2030000,X)+up(30*Q,b);
    if(16*v.ell<=b)
        cost=po_min(cost,up(550000ull*v.ell+30*Q,b));
    return cost;
}

/* Clock comparison with k-fold drop and the shorter boundary charges.
 * fast is the loss from 1/2. The lower endpoint is 1+q0. */
static int band_clock(Band v,U k,V a,V C,V fast,S q0,V pmax,V half){
    const V Q=PO_PRICE;
    ck(k>=3&&k<=8&&C>=Q&&C<=34*Q);
    V b=v.b;
    Launch r=band_launch[v.e][k];
    V lost=up((r.r2+r.r3+r.tau+52)*Q,b);
    if(q0-(S)lost<=-110000 || pmax>160000 || fast>=250000)return 0;
    V piece=18*Q+7*C;
    /* half/1000 is an upper bound on half the corrected speed. */
    V h=po_root(up((k+1)*half*C*1000,b));
    if(h*b<1400*Q)h=up(1400*Q,b);
    V rate=up(up(half*C*1000, h)+2*piece,b);
    V rho=k*rate,gap=rate+up(3*piece+21*Q,b);
    if(rho>18000||gap>7000)return 0;
    V eta=a+h+up(b*(rho+gap),b-1)+up(2*Q,b);
    if(eta>24000 || pmax+eta+up(20*Q,b)>=179000)return 0;
    V W=up((r.tau+v.N+100)*Q,b)+2*eta;
    S G=500000+q0-(S)fast-(S)eta-(S)up((r.r2+r.r3+r.tau+120)*Q,b);
    return band_weight(v,W,G,52,3600,0);
}

static int band_matched(Band v,V d,V cost){
    const V Q=PO_PRICE;
    if(v.b<25*v.ell||d>115000)return 0;
    V b=v.b;
    V a=up(500000ull*v.ell+20*Q,b);
    V x=up(1300000ull*v.ell+60*Q,b);
    V y=up(2800000ull*v.ell+60*Q,b);
    V z=up(d,1000);
    d=z*1000;
    Drop row=band_drop[z];
    V pm=31408+d+x;
    S qm=16300-(S)d;
    if(qm< -62500)qm=-62500;
    if(d+y>170000 || pm>160000 || 500000+pm+d+y>=850000)return 0;
    if((row.width+2*x)*(Q+2*d+2*y)>=264000*Q)return 0;
    for(U k=3;k<=8;k++){
        if(row.slack[k]<=2*x || k*(500000-d-2*y)<=Q)continue;
        V C=Q+up(Q*(v.ell+22),b);
        if(band_clock(v,k,a,C,d+cost,qm-(S)x,pm,2010))return 1;
    }
    return 0;
}

/* SlowDigits (2)-(3): the price of the same discounted comparison
 * on the entire four-digit reference. */
static int band_slow(Band v,V price,V fast){
    const V Q=PO_PRICE;
    if(v.e<2)return 0;
    const U gains[3]={1200,1357,2256};
    V scale=v.e==4?v.B:v.b;
    V u=gains[v.e-2],eta=price+up(380*Q,v.b);
    if(eta>20000)return 0;
    V width=2*eta+up(u*Q,scale)+up((v.N+100)*Q,v.b);
    S gap=512000-(S)fast-(S)eta-(S)up((2*u+410)*Q,scale)-(S)up(122*Q,v.b);
    return band_weight(v,width,gap,45,1500,0);
}

/* Return values describe the proof used on one radix-denominator pair.
 * 1 = empirical full period, 2 = aligned empirical velocity,
 * 3 = direct affine velocity, 4 = signed shifts after the spectral bound. */
static U band_proof(Mod *M,U b,V d){
    if((V)b>=(V)BAND_CAP*M->ell)return 1;
    Band v=band_data(b,M->ell);
    if(band_period(v,d))return 1;
    U f=(b-1)/M->m;
    V cost=band_fast(v,f);
    if(band_matched(v,d,cost))return 2;
    if(56*M->ell<=b)return 0;

    const V Q=PO_PRICE;
    PoPrice p;
    if(!po_price(*M,b,f,&p))return 0;
    V fast=cost+po_min(d,up(p.mean,po_floor_root(b)));
    if(band_slow(v,p.eta,fast) ||
       (p.eta<=20000 && band_clock(v,3,p.eta,1050000,fast,16300,31408,1870)))
        return 3;

    V ip=po_div(M->ell,b);
    U pos[129]={0};
    for(U i=0;i<=128;i++){
        U x=i*b%M->ell,j=i;
        while(j>0&&pos[j-1]>x){pos[j]=pos[j-1];j--;}
        pos[j]=x;
        if(i&1)continue;
        U n=i/2;
        V largest=M->ell-pos[i];
        for(j=1;j<=i;j++)
            if(largest<pos[j]-pos[j-1])largest=pos[j]-pos[j-1];
        V a=up((largest+40)*Q,2*b);
        if(p.eta>46000+a)a=p.eta-46000;
        if(a>20000)continue;
        V x0=p.eta>a?p.eta-a:0;
        V C=n?1500000+po_mul(250000+4*p.eta,n*Q+ip):Q+ip+up(22*Q,b);
        if(C<1160000)C=1160000;
        if(band_clock(v,x0<=18000?3:4,a,C,fast,16300-(S)x0,31408+x0,1870))
            return 4;
    }
    return 0;
}
#endif
