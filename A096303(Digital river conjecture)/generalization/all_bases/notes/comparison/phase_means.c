/* Full-period discrepancy by Parseval on signed doubling orbits. */
#include "mean_bound.h"

enum {B=4194304, N=32, SCALE=65536, ROWS=8};
static U weight[N],realcap[N];
static const U edge[ROWS+1]={56,80,160,240,320,400,600,900,1200};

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
            U d=mean_bound(md,weight,realcap);
            if(d>peak[i]){peak[i]=d;worst[i]=m;}
        }
    }
    for(U i=0;i<ROWS;i++)printf("%u %u %u %u %u\n",
                 edge[i],edge[i+1],n[i],peak[i],worst[i]);
    return 0;
}
