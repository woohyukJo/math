/* Separate upper and lower charges, with optional repetition.
 * Times/bases are used at their least eligible values. */
#ifndef DIRECTED_PATHS_H
#define DIRECTED_PATHS_H
#include "orbit_products.h"
enum {ANGMAX=2048, PATHMAX=12000, MICRO=1000000};
typedef struct {U fee,fixed,rate;} Direction;
typedef struct {Direction side[2]; U d;} Pair;
static U bucket[ANGMAX];
static int cumulative[ANGMAX],left[ANGMAX],right[ANGMAX];
static S col[2][2][ANGMAX+2],hi[PATHMAX][2],lo[PATHMAX][2];
static inline S neighbor(const S *x){return high(x[0],high(x[1],x[2]));}

/* An upper bound for the two signs of the full discrepancy in a common bin. */
static inline U full_mean(U m,U a,U l,U bits){
    U K=1u<<bits;
    ck(K<=ANGMAX&&l>0);
    U y=binary_windows(m,a,l,bits,bucket);
    ck(y==a);
    U count=0;
    for(U i=0;i<K;i++){
        cumulative[i]=(int)count;
        count+=bucket[i];bucket[i]=0;
    }
    ck(count==l);
    int ones=(int)l-cumulative[K/2];
    S diff=0;
    for(U i=0;i<K;i++){
        cumulative[i]+=ones;
        S v=(2ll*cumulative[i]-l)*K-2ll*i*l;
        diff=high(diff,high(v,-v));
    }
    return (U)up((diff+2*l)*MICRO,2ll*l*K);
}

/* pad=0 uses the affine field. Otherwise target the empirical field,
 * with angular separation (pad+2)/K. */
static inline Pair path_pair(U m,U b,U a,U l,U bits,U pad){
    U K=1u<<bits;
    ck(K<=ANGMAX&&K>pad&&l<=b&&l>0&&m<b&&b<=262144);
    U target=5*b/((pad?19:18)*K);
    ck(target>0);
    U t=(l+target-1)/target;
    U s=l/t,r=l%t,L=s+(r!=0);
    ck(t<=PATHMAX&&L<=target);
    Pair pair={0};
    if(pad){
        pair.d=full_mean(m,a,l,bits);
        for(U i=0;i<K;i++){
            right[i]=cumulative[(i+pad)%K]+(i+pad>=K?(int)l:0);
            left[i]=cumulative[(i+K-pad)%K]-(i<pad?(int)l:0);
        }
    }
    for(U k=0;k<K;k++)col[0][0][k+1]=col[0][1][k+1]=0;
    U x=a;
    S peak[2]={0,0};
    for(U j=0;j<t;j++){
        U len=s+(j<r);
        x=binary_windows(m,x,len,bits,bucket);
        U cell[ANGMAX],f=0;
        for(U i=0;i<K;i++){cell[i]=f;f+=bucket[i];bucket[i]=0;}
        ck(f==len);
        S *pp=col[j&1][0]+1,*nn=col[j&1][1]+1;
        S *po=col[(j+1)&1][0]+1,*no=col[(j+1)&1][1]+1;
        pp[-1]=pp[K-1];pp[K]=pp[0];nn[-1]=nn[K-1];nn[K]=nn[0];
        S mx0=-(1ll<<60),mx1=mx0,mn0=-mx0,mn1=mn0,up0=0,up1=0;
        S ones=len-cell[K/2];
        for(U k=0;k<K;k++){
            S a0,a1;
            if(pad){
                S v=(ones+cell[k])*l;
                a0=v-(S)len*right[k];
                a1=(S)len*left[k]-v;
            }else{
                a0=(ones+cell[k])*K-(S)len*(k+K/2);
                a1=-a0;
            }
            up0=high(up0,a0);up1=high(up1,a1);
            po[k]=neighbor(pp+k-1)+a0;
            no[k]=neighbor(nn+k-1)+a1;
            mx0=high(mx0,po[k]);mx1=high(mx1,no[k]);
            mn0=low(mn0,po[k]);mn1=low(mn1,no[k]);
        }
        peak[0]=high(peak[0],up0);peak[1]=high(peak[1],up1);
        hi[j][0]=mx0;hi[j][1]=mx1;lo[j][0]=mn0;lo[j][1]=mn1;
    }
    ck(x==a);
    for(U i=0;i<2;i++){
        S end=hi[t-1][i],top=0,bottom=0;
        for(U j=0;j<t;j++){
            S h=end*((j+1)*s+low(j+1,r));
            top=high(top,hi[j][i]*l-h);
            bottom=low(bottom,lo[j][i]*l-h);
        }
        V E=up(top-bottom,(V)l*(pad?l:K))+2;
        V fixed,fee,rate=0;
        if(!pad){
            ck(end>=0);
            V v=up((V)L*18*MICRO,10*b);
            V d=up(peak[i]+L,K)+1;
            fixed=up((E+d+(L+1)/2)*MICRO+L*v,b);
            fee=up((end+l)*MICRO,(V)l*K)+fixed+v;
        }else{
            V sep=up((pad+2)*MICRO,K);
            rate=up(high(end,0)*MICRO,(V)l*l);
            /* A partial block costs at most its length, or the
             * complete bound plus (1+s) times its complement. */
            V d=up(peak[i],l)+1;
            fixed=up((E+d+L)*MICRO+L*sep,b);
            fee=sep+fixed+2*rate;
        }
        ck(fee<100*MICRO);
        Direction z={(U)fee,(U)fixed,(U)rate};
        pair.side[i]=z;
    }
    return pair;
}
#endif
