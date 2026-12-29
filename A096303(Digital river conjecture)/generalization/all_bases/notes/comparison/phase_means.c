/* Full-period discrepancy by Parseval on signed doubling orbits. */
#include "phase_orbits.h"

enum {B=4194304, N=32, SCALE=65536, ROWS=8};
static U weight[N],realcap[N];
static const U edge[ROWS+1]={56,80,160,240,320,400,600,900,1200};

/* Ceiling of 10^6 times the discrepancy bound.
 * Every odd j stands for all the positive frequencies j*2^h<N. */
static U estimate(Mod M){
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
int main(int argc,char **argv){
    ck(sizeof(U)==4&&sizeof(V)==8&&argc==2);
    U sum=0;
    for(U j=1;j<N;j+=2){
        ck(scanf("%u%u",&weight[j],&realcap[j])==2);
        ck(realcap[j]<=weight[j] && weight[j]<SCALE);
        sum+=2*weight[j];
    }
    ck(sum<=2*SCALE);
    U part=atoi(argv[1]);ck(part<32);
    U lo=B+part*(B/32),hi=lo+B/32;
    U n[ROWS]={0},peak[ROWS]={0},worst[ROWS]={0};
    start(hi);
    for(U f=1;f<=3;f++){
        for(U m=((lo+f-2)/f)|1;m<=(hi-2)/f;m+=2){
            U b=f*m+1;ck(lo<=b && b<hi);
            if((V)m*4*B<=(V)b*b)continue;
            Mod md=init(m);
            U p=b/md.ell;
            if(p<edge[0]||p>=edge[ROWS])continue;
            U i=0;
            while(p>=edge[i+1])i++;
            n[i]++;
            U d=estimate(md);
            if(d>peak[i]){peak[i]=d;worst[i]=m;}
        }
    }
    for(U i=0;i<ROWS;i++)printf("%u %u %u %u %u\n",
                 edge[i],edge[i+1],n[i],peak[i],worst[i]);
    return 0;
}
