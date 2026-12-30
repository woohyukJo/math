/* Integer majorants for the Poisson integral in OrbitAverages.md.
 * Include phase_orbits.h first. All square roots are integer operations. */
#ifndef POISSON_BOUND_H
#define POISSON_BOUND_H

enum {
    PO_N=120, PO_SCALE=1<<26, PO_MAXROWS=208, PO_BINS=224,
    PO_PRICE=1000000, PO_BASE=4194304
};
typedef unsigned char PoByte;

static V po_floor_root(V n){
    if(n<2)return n;
    V x=1,m=n;
    while(m){m>>=2;x<<=1;}
    for(;;){
        V y=(x+n/x)/2;
        if(y>=x)return x;
        x=y;
    }
}
static V po_root(V n){
    V x=po_floor_root(n);
    return x+(x*x!=n);
}
static V po_mul(V a,V b){
    ck(!b || a<=~(V)0/b);
    return up(a*b,PO_PRICE);
}
static V po_div(V a,V b){
    ck(a<=~(V)0/PO_PRICE && b);
    return up(a*PO_PRICE,b);
}
static V po_sqrt(V a){
    ck(a<=~(V)0/PO_PRICE);
    return po_root(a*PO_PRICE);
}
/* Ceiling for log(a/b) in millionths, a>=b. */
static V po_log(V a,V b){
    ck(a>=b && b && a<((V)1<<42));
    V c=0;
    while(a>=2*b){b*=2;c+=693148;}
    V z=po_div(a-b,a+b),zz=po_mul(z,z);
    ck(zz<120000);
    return c+2*z+po_div(2*po_mul(z,zz),3*(PO_PRICE-zz));
}

typedef struct {
    U vec[PO_N],mat[PO_MAXROWS][PO_N];
} PoMatrix;
static PoMatrix *po_sample[PO_BINS+1];
static U po_omega[PO_N],po_chain[PO_N],po_node[PO_MAXROWS][PO_N*2];
static U po_rows;

/* Grid in hundredths. The last row is the infinite tail. */
static void po_prepare(void){
    U mesh[PO_MAXROWS]={0},n=1;
    V total=0;
    while(mesh[n-1]<4000000){
        U a=mesh[n-1],step=3*a/50;
        ck(n+1<PO_MAXROWS);
        mesh[n++]=a+(step<10?10:step);
    }
    po_rows=n+1;
    for(U k=1;k<PO_N;k++){
        U N=PO_N,j=k;
        while(!(j&1))j/=2;
        V w=(V)4*N*N*N+k*(N-k)*N-4*k*k*k;
        po_omega[k]=(U)up(w*10000*PO_SCALE,(V)8*N*N*N*31415*k);
        po_chain[j]+=po_omega[k];
        total+=2*(V)po_omega[k];
        for(U s=0;s<2;s++){
            U c=2*k+s;
            V y=150*k;
            for(U i=0;i<n;i++){
                U delta=mesh[i+(i+1<n)]-mesh[i-(i>0)];
                S u=(S)mesh[i]+(s?357*(S)k:-357*(S)k);
                V num=(V)29*y*delta,den=(V)90*(u*u+y*y);
                ck(num<((V)1<<38));
                po_node[i][c]=(U)up(num*PO_SCALE,den);
            }
            po_node[n][c]=(U)up((V)2000*y*PO_SCALE,
                               (V)3141*(mesh[n-1]-357*k));
        }
    }
    ck(total<2*PO_SCALE);
}
static PoMatrix *po_matrix(U bin){
    ck(bin>=1 && bin<=PO_BINS);
    if(po_sample[bin])return po_sample[bin];
    if(!po_rows)po_prepare();
    PoMatrix *M=po_sample[bin]=calloc(1,sizeof(PoMatrix));
    ck(M!=0);
    V total=0;
    for(U k=1;k<PO_N;k++){
        U odd=k;
        while(!(odd&1))odd/=2;
        /* P <= bin/4. Lower sum for arctan(T)/T by Jensen. */
        V a=(V)192*(12*k)*(12*k),sum=0;
        for(U j=0;j<8;j++)
            sum+=a*PO_SCALE/(a+(V)bin*bin*(3*j*j+3*j+1));
        V rad=up((V)8*k*PO_SCALE*PO_SCALE,sum);
        ck(rad<((V)1<<38));
        V q=up((V)po_omega[k]*po_root(rad*PO_SCALE),PO_SCALE);
        total+=2*q;
        ck(total<12*PO_SCALE);
        for(U s=0;s<2;s++){
            U pos=odd-1+s;
            M->vec[pos]+=(U)q;
            for(U i=0;i<po_rows;i++){
                V w=up(q*po_node[i][2*k+s],PO_SCALE);
                ck(M->mat[i][pos]+w<=0xffffffffu);
                M->mat[i][pos]+=(U)w;
            }
        }
    }
    return M;
}

typedef struct {
    U count;
    PoByte id[PO_N],r[PO_N];
    V omega[PO_N],root_r[PO_N];
} PoClasses;

static void po_classes(PoClasses *o,Mod M){
    U code[PO_N],divisor[PO_N];
    o->count=0;
    for(U j=1;j<PO_N;j+=2){
        U g=gcdx(j,M.m);
        Mod H=g==1?M:init(M.m/g);
        U r=M.ell/H.ell;
        ck(r>0&&r<=g&&H.ell*r==M.ell);
        for(U s=0;s<2;s++){
            U c=orbit_code(&H,s?H.m-j/g:j/g),z=0;
            while(z<o->count && (code[z]!=c || divisor[z]!=g))z++;
            if(z==o->count){
                ck(z<PO_N);
                o->count++;code[z]=c;divisor[z]=g;
                o->r[z]=(PoByte)r;
                o->root_r[z]=po_root((V)r*PO_SCALE*PO_SCALE);
                o->omega[z]=0;
            }
            o->id[j-1+s]=(PoByte)z;
            o->omega[z]+=po_chain[j];
        }
    }
}

/* Bounds for static transform and the oscillating head.
 * The signs of an orbit and its reflection have the same total weight. */
typedef struct {V norm,peak,recip,head;} PoBounds;
static PoBounds po_aggregate(PoClasses *o,PoMatrix *mat){
    const V s=PO_SCALE;
    V sum=0,peak=0,recip=0,all=0,integral=0;
    V ratio[PO_N],group[PO_N]={0};
    for(U j=0;j<PO_N;j++)group[o->id[j]]+=mat->vec[j];
    for(U i=0;i<o->count;i++){
        V w=o->omega[i],r=o->r[i];
        ck(w<2*s && group[i]>0 && group[i]<12*s);
        sum+=r*w*w;
        if(peak<r*w)peak=r*w;
        V rmean=up(group[i]*o->root_r[i],s);
        V a=po_root(rmean*s);
        ratio[i]=up(s*o->root_r[i],a);
        ck(rmean<132*s && a<12*s && ratio[i]<4096*s);
        ck(all<=~(V)0-rmean*a);
        all+=rmean*a;
    }
    for(U k=1;k<PO_N;k++){
        U odd=k;
        while(!(odd&1))odd/=2;
        recip+=up((V)2*po_omega[k]*o->root_r[o->id[odd-1]],s*k);
    }
    for(U i=0;i<po_rows;i++){
        for(U j=0;j<o->count;j++)group[j]=0;
        for(U j=0;j<PO_N;j++)group[o->id[j]]+=mat->mat[i][j];
        V a=0;
        for(U j=0;j<o->count;j++){
            ck(group[j]==0||ratio[j]<=~(V)0/group[j]);
            V z=group[j]*ratio[j];
            if(z>a)a=z;
        }
        integral+=up(a,s);
    }
    V mass=up(all,s);
    ck(mass<1600*s && integral<1600*s);
    PoBounds res={po_div(po_root(sum),s),po_div(peak,s),po_div(recip,s),
                  po_mul(po_div(mass,s),po_div(integral,s))};
    return res;
}

static V po_min(V a,V b){return a<b?a:b;}


/* SignedClockShifts. A shift with j whole clocks costs only the last
 * partial clock in the argument. The displacement charge includes j. */
static int po_match_trial(U b,U ell,V price0,V fast){
    /* centered j = -n,...,n have the same cyclic gaps as 0,...,2n */
    const V Q=PO_PRICE;
    V ip=po_div(ell,b);
    U positions[129]={0};
    for(U k=0;k<=128;k++){
        U x=k*b%ell, i=k;
        while(i>0&&positions[i-1]>x){positions[i]=positions[i-1];i--;}
        positions[i]=x;
        if(k&1)continue;
        U n=k/2;
        V largest=ell-positions[k];
        for(i=1;i<=k;i++)
            if(largest<positions[i]-positions[i-1])largest=positions[i]-positions[i-1];
        V p2=up((largest+40)*Q,2*b);
        if(price0>46000+p2)p2=price0-46000;
        if(p2>17000)continue;
        V ec=price0>p2?price0-p2:0;
        V C=1500000+po_mul(250000+4*price0,n*Q+ip);
        if(n==0)C=Q+ip+up(22*Q,b);
        if(C<1160000)C=1160000;
        V D=224*Q+15*C;
        V m=ec<=18000?3:4,rc=m==3?322:370;
        /* Balance the reflected window and its rate. */
        V h=po_root(up((m+1)*1862*C*1000,b));
        if(h*b<4*1500*Q)h=up(6000*Q,b);
        V rate=up(up(1862*C*Q,1000*h)+2*D,b);
        V rho=m*rate,gap=rate+up(3*D+21*Q,b);
        if(rho>16000||gap>6000)continue;
        V eta=p2+h+up(b*(rho+gap),b-1)+up(2*Q,b);
        if(eta>20500)continue;
        V width=rc+2*eta+up(1500*Q,b);
        V price=up(96300*Q,b);
        if(width<price)width=price;
        V G=516300-fast-ec-3*rc-eta-up(120*Q,b);
        if(20*(width+3600)>963000)continue;
        V logn=po_log(963000+(V)b*width,963000);
        if(G*963000>width*logn)return 1;
    }
    return 0;
}

typedef struct {V eta,mean,delta,smoother;} PoPrice;

/* The same discounted motion estimate is valid down to 2^18. */
static int po_price(Mod M,U b,U d,PoPrice *out){
    ck(b>=262144 && b<40960000 && d>=1 && d<56 && b==M.m*d+1);
    ck((V)M.ell*56>b);
    const V Q=PO_PRICE,pi=3141590,pi_hi=3141600,W=1641100;
    U bin=(U)up((V)4*b,M.ell);
    PoMatrix *mat=po_matrix(bin);
    PoClasses orbits;
    po_classes(&orbits,M);
    PoBounds a=po_aggregate(&orbits,mat);
    V P=po_div(b,M.ell),ip=po_div(M.ell,b),t=M.phi/M.ell;
    V R=po_floor_root(b),inv=po_sqrt(up(Q,d)),gamma=po_mul(P,inv);
    V theta=po_div(t-1,t);
    V amp=po_min(po_mul(theta,W),po_mul(po_sqrt(theta),a.norm));
    /* Time mean is used in L and for the fast coefficient. The main
     * discounted sum below already includes the zero frequency. */
    V mean=up(R*Q,240)+po_mul(gamma,amp)+up(2*po_mul(P,W)+8*Q,R);
    V p=Q+up(ip*ip,12*Q),q=p+up(ip,2);
    V v2=up(4*po_mul(po_mul(q,P),po_mul(W,po_min(W,a.peak))),d*R);
    V L=up(mean,R)+po_sqrt(v2);
    V h=up(2*(804000+L),3);
    V C=p+po_mul(q,po_mul(h,h));
    if(a.head>400*Q)return 0;
    V head=po_sqrt(up(3*po_mul(po_mul(pi_hi,P),po_mul(C,a.head)),2*d));
    /* Direct and grouped estimates for the one endpoint. */
    V sum1=po_mul(1500000+po_log(2*R*Q,pi),W)-3283400;
    V fixed1=sum1+up(po_mul(P,a.recip),6);
    V sum2=po_mul(1500000+po_log(po_div(6*R*Q,pi),P-1),a.norm);
    V fixed2=sum2+po_mul(595000,W)+up(po_mul(P,a.recip)*676,2628);
    V fixed=po_mul(inv,po_div(po_min(fixed1,fixed2),pi));
    V delta=up(up(R*Q,240)+up(8*Q,R)+head+fixed,R);
    V radius=up(Q,6*R);
    V smoother=up(radius,3)+po_mul(5100000,po_mul(radius,radius));
    V eta2=delta+po_mul(5100000,radius)+smoother+up(25*Q,b);
    if(eta2>62000)return 0;

    *out=(PoPrice){eta2,mean,delta,smoother};
    return 1;
}

/* Outer bounds in millionths. A positive return selects the direct
 * comparison (1) or signed clock shifts (2). Zero leaves the pair
 * to the ordered phase test. */
static int po_accept(Mod M,U b,U d){
    ck(b>=PO_BASE&&b<2*PO_BASE && d>=1&&d<=3 && b==M.m*d+1);
    PoPrice cost;
    if(!po_price(M,b,d,&cost))return 0;
    const V Q=PO_PRICE,pi=3141590;
    V eta2=cost.eta,mean=cost.mean,delta=cost.delta,smoother=cost.smoother;
    V P=po_div(b,M.ell),ip=po_div(M.ell,b),R=po_floor_root(b);
    V inv=po_sqrt(up(Q,d));

    /* Fast coefficient by the fixed radius in PrimitiveReward. */
    V gap=up(507ull*PO_BASE,d*b);
    V logterm=1500000+po_log(po_div(1200*Q,pi),P-1);
    V X=556+up(po_mul(po_mul(1146000,logterm),inv),R)+up(gap*ip,Q);
    ck(X<=5250);
    V fast=5000+gap+po_mul(2010000,X)+7+up(mean,R);
    if(fast>80000)return 0;
    /* The same affine return, followed by the two weight tests. */
    if(eta2>17000 || 2*delta+smoother+up(13*Q,b)>35000)goto match;
    V eta=eta2+up(5500000,R)+up(2600*Q,b);
    if(eta>20500)goto match;
    V width=322+2*eta+up(1500*Q,b);
    V price=up(96300*Q,b);
    if(width<price)width=price;
    V G=516300-fast-3*322-eta-up(120*Q,b);
    if(20*(width+3600)>963000)goto match;
    V logn=po_log(963000+(V)b*width,963000);
    if(G*963000>width*logn)return 1;
match:
    return 2*po_match_trial(b,M.ell,eta2,fast);
}
#endif
