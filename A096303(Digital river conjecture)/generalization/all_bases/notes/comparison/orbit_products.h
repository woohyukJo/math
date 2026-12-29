/* Unit orbits modulo an odd integer, including reflection.
 * See OrderedGrid. Uses the least-prime sieve from phase_orbits.h. */
#ifndef ORBIT_PRODUCTS_H
#define ORBIT_PRODUCTS_H
#include "phase_orbits.h"

/* A unit of order phi on the odd prime power Q. */
static U generator(U Q,U phi){
    for(U g=2;g<Q;g++)if(gcdx(Q,g)==1){
        U n=phi;
        while(n>1){
            U p=sieve[n];
            if(power(g,phi/p,Q)==1)break;
            do{n/=p;}while(n%p==0);
        }
        if(n==1)return g;
    }
    exit(9);
    return 0;
}

/* Choose representatives in a product of cyclic groups. At most
 * one factor needs halving when adjoining the element -1. */
static U representatives(const Mod *M,U *reps,U cap){
    U m=M->m,period=1,prod=1,signed_pair=0,size=1;
    reps[0]=0;
    for(U i=0;i<M->c;i++){
        U Q=M->L[i],phi=Q-Q/sieve[Q],l=M->r[i];
        U ord=l/gcdx(l,period);
        U count=phi/ord;
        period*=ord;
        prod*=Q;
        if(!signed_pair&&(period%2||power(2,period/2,prod)!=prod-1)){
            ck(count%2==0);
            count/=2;
            signed_pair=1;
        }
        ck(count>0&&(V)count*size<=cap);
        U g=count>1?generator(Q,phi):1;
        U id=(m/Q)*power(m/Q,phi-1,Q);
        ck(id<m&&id%Q==1);
        U coord=id;
        for(U j=count;j>0;j--){
            for(U h=0;h<size;h++){
                U x=reps[h]+coord;
                reps[h+(j-1)*size]=x>=m?x-m:x;
            }
            coord=(V)coord*g%m;
        }
        size*=count;
    }
    ck(prod==m&&period==M->ell&&(V)size*period*(1+signed_pair)==M->phi);
    return size;
}

/* floor(2^40 x/m) supplies 30 consecutive binary prefixes,
 * up to 11 bits apiece. All 30 shifted leading bits are exact. */
static inline U binary_windows(U m,U x,U s,U bits,U *hist){
    U bins=1u<<bits;
    for(;s>=30;s-=30){
        V q=((V)x<<40)/m;
#define HIT(i) hist[(q>>(40-bits-(i)))&(bins-1)]++
        HIT(0); HIT(1); HIT(2); HIT(3); HIT(4); HIT(5);
        HIT(6); HIT(7); HIT(8); HIT(9); HIT(10); HIT(11);
        HIT(12); HIT(13); HIT(14); HIT(15); HIT(16); HIT(17);
        HIT(18); HIT(19); HIT(20); HIT(21); HIT(22); HIT(23);
        HIT(24); HIT(25); HIT(26); HIT(27); HIT(28); HIT(29);
#undef HIT
        x=(x<<30)-m*(U)(q>>10);
    }
    if(s){
        V q=((V)x<<40)/m;
        for(U i=0;i<s;i++)hist[(q>>(40-bits-i))&(bins-1)]++;
        x=(x<<s)-m*(U)(q>>(40-s));
    }
    return x;
}
#endif
