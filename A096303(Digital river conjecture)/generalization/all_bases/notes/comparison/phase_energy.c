/* PhaseEnergy and PhaseGrid. C11. Rebuild with verify_phase_energy.py.
 * The square root supplied by libm is used only as an initial guess.
 * All comparisons and all upper roundings are integer operations. */
#include "phase_kernels.h"

static U stride[3]={16,32,64};
static U ratio[3]={16,32,128};
/* Cross-check on complete doublings, independent of the orbit key. */
static U exhaustive(Mod md){
    U m=md.m,n=0;
    int lab[N];
    Case a={0};
    for(int j=0;j<N;j++)lab[j]=-1;
    classify(&a,md);
    for(U i=0;i<N;i++)if(lab[i]<0){
        U j=(i&1)?m-i:i+1,k=j,period=0;
        do{
            if(k<N && k%2)lab[k-1]=n;
            if(m-k<N && (m-k)%2)lab[m-k]=n;
            k=k*2%m;
            period++;
        }while(k!=j);
        ck(period*a.rh[i]==md.ell);
        n++;
    }
    ck(n==a.h);
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        ck((lab[i]==lab[j])==(a.cls[i]==a.cls[j]));
        if(lab[i]==lab[j])ck(a.rh[i]==a.rh[j]);
    }
    return n;
}
static void audit(void){
    start(12582912U);
    U n=0,sets=0;
    for(U m=241;m<=4095;m+=2){
        Mod md=init(m);
        U q=1,t=0;
        do{q=q*2%m;t++;}while(q!=1);
        ck(md.ell==t);
        if(md.phi/t>=2 && md.phi/t<40){
            sets+=exhaustive(md);
            n++;
        }
    }
    U list[]={8403331,8478409,8470261,8514769,8448059,8491561,8572061,8403937,
              8495653,8523841,10495117,11264289,8622507,8767893,10485759};
    for(U i=0;i<sizeof(list)/sizeof(*list);i++){
        Mod md=init(list[i]);
        if(3*md.ell<md.m+1 && 40*md.ell>md.m+1){
            sets+=exhaustive(md);n++;
        }
    }
    printf("checked %u moduli and %u classes\n",n,sets);
}
int main(int argc,char **argv){
    ck(sizeof(V)==8 && sizeof(U)==4 && sizeof(S)==8);
    if(argc==1){audit();return 0;}
    ck(argc==2);
    int task=atoi(argv[1]);ck(task>=0 && task<16);
    U begin=BASE+task*SPAN,end=begin+SPAN;
    /* m=b-1. All even b in this half-open interval occur once. */
    C=540000;
    input();
    start(end);
    Case *a=calloc(SPAN/2,sizeof(Case));ck(a!=0);
    U size=0;
    for(U m=begin-1;m<end-1;m+=2){
        Mod M=init(m);
        if(3*M.ell>=m+1 || 40*M.ell<=m+1)continue;
        Case *r=a+size++;
        classify(r,M);
        U stat[7];
        U strength=mean_norms(r,stat),group=(m+1)/M.ell;
        U level=strength>=108*STAT?2:strength>=94*STAT?1:0;
        r->bin=(U)((V)(m+1)*ratio[level]/M.ell);
        r->row=40*level+group;
        Report *w=out+r->row;
        if(!w->count)w->first=m;
        w->last=m;w->count++;
        for(U j=0;j<7;j++)w->static_max[j]=(U)mx(w->static_max[j],stat[j]);
    }
    qsort(a,size,sizeof(Case),cmp);
    for(U i=0,j=0;i<size;i=j){
        for(j=i+1;j<size && a[i].row==a[j].row && a[i].bin==a[j].bin;j++){}
        U p=a[i].bin,t=a[i].row/40,D=stride[t],L=ratio[t],n=(U)up(680*L,p);
        ck(n<=NV && 3*L<=p && p<40*L && D<=MAXD && L<=256);
        for(U s=0;s<(465*D+99)/100;s++){
            prepare(n,p,L,s,D);
            for(U h=i;h<j;h++)measure(a+h,n,p,L,s);
        }
    }
    printf("%d %u\n",task,size);
    for(U j=0;j<ROWS;j++){
        Report *w=out+j;
        if(!w->count)continue;
        U D=stride[j/40],L=ratio[j/40];
        printf("%u %u %u %u %u %u",j,D,L,w->count,w->first,w->last);
        for(U k=0;k<7;k++)printf(" %u",w->static_max[k]);
        for(U s=0;s<(465*D+99)/100;s++)for(U k=0;k<4;k++)printf(" %u",w->angle[s].a[k]);
        printf("\n");
    }
    return 0;
}
