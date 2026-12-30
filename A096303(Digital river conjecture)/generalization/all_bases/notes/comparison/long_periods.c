/* Cheap phase estimates, for P<40 and b f <6400^2. */
#define CUTB 40960000
#define BASEB 8388608
#define PHASE_VMAX 680
#include "phase_kernels.h"
#include "poisson_bound.h"

/* BandEntrance (10) and (11) with common launch counts. */
static int enter(U b,V price,V C,V fast,V ec,U k){
    const V Q=PO_PRICE,sig=966000,q=163840;
    if(C>34*Q||price>17000||ec>46000||fast>150000)return 0;
    V r2=k==3?163:195, r3=k==3?1007:1160, tau=k==3?1850:2124;
    V h=po_root(up((k+1)*1870*C*1000,b));
    V block=18*Q+7*C;
    V rate=up(up(1870*C*1000,h)+2*block,b);
    V rho=k*rate,gap=rate+up(3*block+21*Q,b);
    V eta=price+h+up((V)b*(rho+gap),b-1)+up(2*Q,b);
    if(h*b<1400*Q||rho>18000||gap>7000||eta>24000)return 0;
    V W=2*eta+up((tau+1800)*Q,b);
    V G=516300-fast-ec-eta-up((r2+r3+tau+120)*Q,b);
    for(V t=0;t<=3600;t+=3600){
        V a=W+t,p=up(sig*q,b);
        if(a<p)a=p;
        if(20*a>=sig)return 0;
        V logn=po_log(sig+(V)b*a,sig);
        if(a*logn>=(G+52*t/3)*sig)return 0;
    }
    return 1;
}

/* Signed whole clocks give a second use of the location estimate. */
static int deal(Mod md,U b,U f,PoPrice *v){
    const V Q=PO_PRICE;
    if(!po_price(md,b,f,v))return 0;
    V L=md.ell;
    V fast=13100+up(v->mean,po_floor_root(b));
    if(enter(b,v->eta,1050000,fast,0,3))return 1;
    V ip=po_div(L,b);
    U pos[129]={0};
    for(U j=0;j<=128;j++){
        U rem=(V)j*b%L,i=j;
        while(i&&pos[i-1]>rem){pos[i]=pos[i-1];i--;}
        pos[i]=rem;
        if(j&1)continue;
        V n=j/2,max=L-pos[j];
        for(i=1;i<=j;i++){
            U dx=pos[i]-pos[i-1];
            if(max<dx)max=dx;
        }
        V a=up((max+40)*Q,2*b);
        if(v->eta>46000+a)a=v->eta-46000;
        if(a>17000)continue;
        V ec=v->eta>a?v->eta-a:0;
        V C=n?1500000+po_mul(250000+4*v->eta,n*Q+ip):Q+ip+up(22*Q,b);
        if(C<1160000)C=1160000;
        if(enter(b,a,C,fast,ec,ec<=18000?3:4))return 2;
    }
    return 0;
}

/* Scan all pairs with b=f*m+1 and b*f below CUTB. Print the pairs
 * needing an estimate with the four kernels. */
static void screen(U first,U end){
    ck(first<end && end<=CUTB && first>=1);
    start(end);
    U n[4]={0};
    for(U m=first|1;m<end;m+=2){
        if(m*4<BASEB-1)continue;
        Mod md=init(m);
        for(U f=1;f<=4;f++){
            U b=m*f+1;
            if(b<BASEB || b*f>=CUTB)continue;
            if((V)40*md.ell<=b){n[3]++;continue;}
            PoPrice v={0};
            int x=deal(md,b,f,&v);
            if(!x)printf("%u %u\n",m,f);
            n[x]++;
        }
    }
    printf("total %u %u %u %u\n",n[0],n[1],n[2],n[3]);
}

enum {GRID=16, ANGLES=75};
static void write_rows(void){
    for(U j=0;j<40;j++){
        Report *w=out+j;
        if(!w->count)continue;
        printf("%u %u",j,w->count);
        for(U k=0;k<7;k++)printf(" %u",w->static_max[k]);
        for(U i=0;i<ANGLES;i++)
            for(U t=0;t<4;t++)printf(" %u",w->angle[i].a[t]);
        printf("\n");
    }
}

/* Projection bound. The same r applies on both signs and on every
 * power-of-two multiple of one odd part j, across the whole time sum. */
static void project(U first,U end){
    ck(1<=first && first<end && end<=40);
    for(U p=first*GRID;p<end*GRID;p++){
        Report *w=out+p/GRID;
        U n=(U)up(680*GRID,p);
        ck(n<=NV);
        w->count++;
        for(U i=0;i<ANGLES;i++){
            prepare(n,p,GRID,i,GRID);
            V total[4]={0};
            for(U j=1;j<N;j+=2){
                V best[4]={0};
                for(U r=1;r<=j && r<=n;r++){
                    V val[4]={0};
                    for(U v=r;v<=n;v+=r){
                        Raw *a=kernel+(j-1)*n+v-1;
                        for(U t=0;t<4;t++)val[t]+=(V)a->a[t]+a[n].a[t];
                    }
                    for(U t=0;t<4;t++){
                        V x=up(val[t]*(rad[r]+1),H);
                        if(best[t]<x)best[t]=x;
                    }
                }
                for(U t=0;t<4;t++)total[t]+=best[t];
            }
            for(U t=0;t<4;t++){
                V h=up(total[t]*(p+1),GRID);
                ck(h<((V)1<<42));
                V y=up(h*SCALE,UNIT);
                ck(y<((V)1<<32));
                if(w->angle[i].a[t]<y)w->angle[i].a[t]=(U)y;
            }
        }
    }
    write_rows();
}

/* Grouped bound. The driver partitions by f, then takes maxima over
 * every part at the same f and integer part of b/ell. */
static void joint(U f,U size,U limit){
    ck(f>=1 && f<=4 && size && size<=100000 && limit<CUTB);
    start(limit);
    Case *a=calloc(size,sizeof(Case));
    ck(a!=0);
    for(U i=0;i<size;i++){
        U m;
        ck(scanf("%u",&m)==1 && (m&1) && m>2 && m<=limit);
        U b=m*f+1;
        Mod md=init(m);
        ck(BASEB<=b && b*f<CUTB && 8*md.ell<b && b<40*md.ell);
        Case *r=a+i;
        classify(r,md);
        U stat[7];
        mean_norms(r,stat);
        r->bin=(U)((V)b*GRID/md.ell);
        r->row=b/md.ell;
        Report *w=out+r->row;
        w->count++;
        for(U j=0;j<7;j++)w->static_max[j]=(U)mx(w->static_max[j],stat[j]);
    }
    qsort(a,size,sizeof(Case),cmp);
    for(U i=0,j=0;i<size;i=j){
        for(j=i+1;j<size && a[i].bin==a[j].bin;j++){}
        U p=a[i].bin,n=(U)up(680*GRID,p);
        ck(n<=NV && 8*GRID<=p && p<40*GRID);
        for(U s=0;s<ANGLES;s++){
            prepare(n,p,GRID,s,GRID);
            for(U h=i;h<j;h++)measure(a+h,n,p,GRID,s);
        }
    }
    write_rows();
}

int main(int argc,char **argv){
    ck(sizeof(V)==8 && sizeof(U)==4 && sizeof(S)==8);
    ck(argc==4 || argc==5);
    U kind=atoi(argv[1]),x=atoi(argv[2]),y=atoi(argv[3]);
    if(kind==1 && argc==4)screen(x,y);
    else{
        C=540000;
        input();
        if(kind==2 && argc==4)project(x,y);
        else if(kind==3 && argc==5)joint(x,y,atoi(argv[4]));
        else ck(0);
    }
    return 0;
}
