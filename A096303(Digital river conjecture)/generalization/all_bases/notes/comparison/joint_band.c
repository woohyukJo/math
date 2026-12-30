/* PhaseEnergy on selected denominator/radix pairs from BandScan.
 * Each invocation handles one integer part of the period ratio.
 * No cycle is listed. */
#define PHASE_PRIMITIVE 1
#define PHASE_VMAX 136
#include "phase_kernels.h"

static int by_bin(const void *x,const void *y){
    const Case *a=x,*b=y;
    return (int)a->bin-(int)b->bin;
}

int main(int argc,char **argv){
    ck(argc==7);
    U L=atoi(argv[1]),D=atoi(argv[2]),band=atoi(argv[3]);
    C=(S)atoi(argv[4])*3000;
    U size=atoi(argv[5]),limit=atoi(argv[6]),angles=up(465*D,100);
    ck(8<=L && L<=128 && 8<=D && D<=MAXD && 5<=band && band<40);
    ck(16*H/10<=C && C<=28*H/10);
    ck(size && size<=300000 && limit<BASE);
    input();
    start(limit);
    Case *a=calloc(size,sizeof(Case));
    ck(a!=0);
    for(U i=0;i<size;i++){
        U m,b,row;
        ck(scanf("%u%u%u",&m,&b,&row)==3);
        ck(m>119 && (m&1) && m<=limit && row<ROWS);
        ck(BASE/2<=b && b<BASE && !((b-1)%m));
        Mod md=init(m);
        ck(b/md.ell==band);
        Case *r=a+i;
        classify(r,md);
        U stat[7];
        mean_norms(r,stat);
        r->bin=(U)((V)b*L/md.ell);
        r->row=row;
        Report *w=out+r->row;
        w->count++;
        for(U j=0;j<7;j++)w->static_max[j]=(U)mx(w->static_max[j],stat[j]);
    }
    qsort(a,size,sizeof(Case),by_bin);
    for(U i=0,j=0;i<size;i=j){
        for(j=i+1;j<size && a[i].bin==a[j].bin;j++){}
        U p=a[i].bin,n=(U)up(680*L,p);
        ck(n<=NV && 5*L<=p && p<40*L);
        for(U s=0;s<angles;s++){
            prepare(n,p,L,s,D);
            for(U h=i;h<j;h++)measure(a+h,n,p,L,s);
        }
    }
    for(U j=0;j<ROWS;j++){
        Report *w=out+j;
        if(!w->count)continue;
        printf("%u %u",j,w->count);
        for(U k=0;k<7;k++)printf(" %u",w->static_max[k]);
        for(U i=0;i<angles;i++)
            for(U t=0;t<4;t++)printf(" %u",w->angle[i].a[t]);
        printf("\n");
    }
    return 0;
}
