/* Moving comparisons with the actual full-period distribution. */
#include "orbit_products.h"

enum {MAXK=2048,MAXT=10000, B0=262144, END=8388608};
typedef struct {U fee,fixed,r0,mean;} Score;
static int zer[MAXK],cm[MAXK],cp[MAXK];
static U cnt[MAXK];
static S p[2][MAXK+8],n[2][MAXK+8],top[MAXT][2],bot[MAXT][2];
static inline S best(const S *v,U rad){
    S r=v[0];
    for(U i=1;i<=2*rad;i++)r=high(r,v[i]);
    return r;
}
/* K=2^bits. Angular separation is (pad+rad+1)/K. */
static inline Score dp(U m,U b,U a,U l,U bits,U rad,U pad){
    U K=1u<<bits;
    ck(K<=MAXK && rad>=1 && rad<=4 && pad<K);
    U target=5*b*rad/(19*K);
    U count=(l+target-1)/target;
    U s=l/count,r=l%count,L=s+(r!=0);
    ck(count<=MAXT && L<=target && L>0);
    U x=binary_windows(m,a,l,bits,cnt);
    ck(x==a);
    int mass=0;
    for(U k=0;k<K;k++){
        p[0][k+rad]=n[0][k+rad]=0;
        zer[k]=mass;
        mass+=(int)cnt[k];cnt[k]=0;
    }
    ck(mass==(int)l);
    int ones=mass-zer[K/2];
    S mx=0;
    for(U k=0;k<K;k++){
        cp[k]=ones+zer[(k+pad)%K]+(k+pad>=K?mass:0);
        cm[k]=ones+zer[(K+k-pad)%K]-(k<pad?mass:0);
        S h=(2ll*(ones+zer[k])-l)*K-2ll*l*k;
        mx=high(mx,high(h,-h));
    }
    U mean=(U)up((mx+2*l)*1000000,2ll*K*l);
    for(U j=0;j<count;j++){
        U len=s+(j<r);
        x=binary_windows(m,x,len,bits,cnt);
        S *pp=p[j&1],*nn=n[j&1],*po=p[(j+1)&1]+rad,*no=n[(j+1)&1]+rad;
        for(U i=0;i<rad;i++){
            pp[i]=pp[i+K];nn[i]=nn[i+K];
            pp[i+K+rad]=pp[i+rad];nn[i+K+rad]=nn[i+rad];
        }
        int cell[MAXK],u=0;
        for(U k=0;k<K;k++){
            cell[k]=u;
            u+=(int)cnt[k];cnt[k]=0;
        }
        ck(u==(int)len);
        S tp=-(1ll<<60),bp=1ll<<60,tn=tp,bn=bp;
        S h=((S)len-cell[K/2])*l;
        for(U k=0;k<K;k++){
            S base=(S)cell[k]*l+h;
            po[k]=best(pp+k,rad)+base-(S)len*cp[k];
            no[k]=best(nn+k,rad)-base+(S)len*cm[k];
            tp=high(tp,po[k]);bp=low(bp,po[k]);tn=high(tn,no[k]);bn=low(bn,no[k]);
        }
        top[j][0]=tp;bot[j][0]=bp;top[j][1]=tn;bot[j][1]=bn;
    }
    ck(x==a);
    S r0=0,E=0;
    for(U i=0;i<2;i++){
        S end=top[count-1][i];
        S slope=end/(S)l+(end>0&&end%l!=0);
        ck(slope*l>=end && (slope-1)*l<end);
        S h=0,g=0;
        for(U j=0;j<count;j++){
            S d=(j+1)*s+low(j+1,r);
            h=high(h,top[j][i]-slope*d);
            g=low(g,bot[j][i]-slope*d);
        }
        E=high(E,h-g);
        r0=high(r0,slope);
    }
    V e=up(E,l)+1;
    V U0=up((e+2*L)*1000000,b);
    V rate=up((V)r0*1000000,l);
    Score out={(U)(up((1+pad+rad)*1000000,K)+U0+2*rate),(U)U0,(U)rate,mean};
    return out;
}

/* A caller can supply a specific finer grid, or request the default. */
int main(int argc,char **argv){
    ck(sizeof(U)==4&&sizeof(S)==8&&(argc==1||argc==4));
    U bits=0,rad=0,pad=0;
    if(argc==4){
        bits=atoi(argv[1]);rad=atoi(argv[2]);pad=atoi(argv[3]);
        ck(bits>=8&&bits<=11&&rad>=1&&rad<=4&&pad<40);
    }
    for(;;){
        U m,b,a,l;
        int k=scanf("%u%u%u%u",&m,&b,&a,&l);
        if(k<0)break;
        ck(k==4&&m>2&&m<b&&a>0&&a<m&&b>=B0&&b<END&&l>0&&l<=b);
        Score x=bits?dp(m,b,a,l,bits,rad,pad):
                b<524288?dp(m,b,a,l,10,1,9):dp(m,b,a,l,9,1,3);
        printf("%u %u %u %u\n",x.mean,x.fee,x.fixed,x.r0);
    }
    return 0;
}
