/* Signed low-frequency weights, shared by the two phase scans. */
#ifndef MEAN_BOUND_H
#define MEAN_BOUND_H
#include "phase_orbits.h"

/* Ceiling of 10^6 times the discrepancy bound.
 * Every odd j stands for all the positive frequencies j*2^h<N. */
static U mean_bound(Mod M,const U *weight,const U *realcap){
    enum {N=32, SCALE=65536};
    ck(M.m>N&&M.m<8388608);
    U div[N],times[N],code[N],s=0,w[N]={0};
    for(U j=1;j<N;j+=2){
        U g=gcdx(j,M.m);
        Mod md=g==1?M:init(M.m/g);
        int real=(md.ell%2==0 && power(2,md.ell/2,md.m)==md.m-1);
        U v=j/g;
        for(U i=0;i<2;i++){
            U id=orbit_code(&md,i?md.m-v:v);
            U h=0;
            while(h<s && (div[h]!=g || code[h]!=id))h++;
            if(h==s){
                ck(s<N);
                div[s]=g;code[s]=id;times[s]=M.ell/md.ell;
                ck(times[s]>0&&times[s]<=g&&times[s]*md.ell==M.ell);
                s++;
            }
            w[h]+=real?realcap[j]:weight[j];
        }
    }
    V norm=0;
    for(U h=0;h<s;h++)norm+=(V)w[h]*w[h]*times[h];
    V square=norm*M.m;
    ck(square<(1ull<<63));
    V a=0,b=1ull<<32;
    while(b-a>1){
        V k=(a+b)/2;
        if(k*k<=square)a=k;else b=k;
    }
    ck(a*a<=square && b<(1ull<<32) && square<b*b);
    return 15625+(U)up(b*1000000,(V)SCALE*M.ell);
}

#endif
