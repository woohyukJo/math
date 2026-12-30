/* The projection estimate of LongPeriods. The input specifies a
 * rectangle of period ratios and slopes. No orbit is generated. */
#define PHASE_PRIMITIVE 1
#define PHASE_VMAX 680
#include "phase_kernels.h"

static U mult[N][N];

static U phi(U x){
    U res=x;
    for(U k=2;k*k<=x;k++)if(x%k==0){
        res-=res/k;
        while(x%k==0)x/=k;
    }
    if(x>1)res-=res/x;
    return res;
}

/* Smallest admissible g for each odd part j and order ratio r.
 * All divisors are <=119, independently of the radix. */
static void factors(void){
    for(U j=1;j<N;j+=2)for(U g=1;g<=j;g+=2)if(j%g==0){
        for(U d=1;d<=g;d+=2)if(g%d==0 && gcdx(d,g/d)==1){
            U q=d*phi(g/d);
            for(U r=1;r<=q;r++)if(q%r==0 && !mult[j][r])
                mult[j][r]=(U)up((V)r*H*H,rad[g]);
        }
    }
}

/* Both signs and all powers of two have the same order ratio.
 * Maximize only after summing over all multiples of that ratio. */
static void project(Raw *dst,U n,U p,U L){
    V total[4]={0};
    for(U j=1;j<N;j+=2){
        V best[4]={0};
        for(U r=1;r<=j && r<=n;r++)if(mult[j][r]){
            V val[4]={0};
            for(U v=r;v<=n;v+=r){
                Raw *a=kernel+(j-1)*n+v-1;
                for(U t=0;t<4;t++)val[t]+=(V)a->a[t]+a[n].a[t];
            }
            for(U t=0;t<4;t++){
                V x=up(val[t]*mult[j][r],H);
                if(best[t]<x)best[t]=x;
            }
        }
        for(U t=0;t<4;t++)total[t]+=best[t];
    }
    for(U t=0;t<4;t++){
        V h=up(total[t]*(p+1),L);
        ck(h<((V)1<<42));
        V y=up(h*SCALE,UNIT);
        ck(y<((V)1<<32));
        if(dst->a[t]<y)dst->a[t]=(U)y;
    }
}

int main(int argc,char **argv){
    ck(argc==6);
    U L=atoi(argv[1]),D=atoi(argv[2]),first=atoi(argv[3]),end=atoi(argv[4]);
    C=(S)atoi(argv[5])*3000;
    ck((L==32 || L==48) && (D==64 || D==128));
    ck(L<=first && first<end && end<=40*L && 19*H/10<=C && C<=27*H/10);
    U count=up(D*465,100);
    ck(count<=WIDTH);
    input();
    factors();
    for(U p=first;p<end;p++){
        U n=(U)up(680*L,p);
        ck(n<=NV);
        for(U i=0;i<count;i++){
            prepare(n,p,L,i,D);
            project(out[0].angle+i,n,p,L);
        }
    }
    printf("%u %u %u %u %u\n",first,end,L,D,(U)C);
    for(U i=0;i<count;i++){
        Raw *w=out[0].angle+i;
        printf("%u %u %u %u\n",w->a[0],w->a[1],w->a[2],w->a[3]);
    }
    return 0;
}
