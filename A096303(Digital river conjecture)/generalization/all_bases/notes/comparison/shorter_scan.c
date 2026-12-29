/* C11. First comparison in the band from 65536 to 262143.
 * A remaining tuple is reconsidered by the accompanying checker. */
#include "directed_paths.h"
enum {BASE=65536,END=262144,PART=2048,CAP=24000};
static U reps[CAP];
static const U periods[]={135,145,155,165,180,230,270,325,410,560,750,960,1400,2500,4300};
static const U limits[]={30,40,60,80,100,125,150,190,225,260,280,300,320,340,350};
static int fits(U b,U l,U d){
    for(U k=0;k<sizeof(periods)/sizeof(*periods);k++)
        if((V)periods[k]*l<=b&&d<=1000*limits[k])return 1;
    return 0;
}
static int good(Direction x){
    return x.fixed<=4000&&x.rate<=4000&&x.fee<=25000;
}
static void scan(U part){
    U begin=part*PART,end=begin+PART;
    start(end);
    V small=0,n=0,total=0,vol=0,all=0,solved=0,leftover=0;
    for(U m=begin+1;m<end;m+=2){
        if(m<3||m+1==END)continue;
        Mod md=init(m);
        U l=md.ell;
        if(l<=10){small++;continue;}
        U b=1+((BASE+m-2)/m)*m;
        ck(b<END&&b>=BASE&&(b-1)%m==0&&b<BASE+m);
        U count=representatives(&md,reps,CAP);
        n++;total+=count;all+=md.phi/l;vol+=(V)count*l;
        for(U i=0;i<count;i++){
            U a=reps[i];
            if(b>=135*l){
                U d=full_mean(m,a,l,8);
                if(!fits(b,l,d))d=full_mean(m,a,l,11);
                if(fits(b,l,d)){solved++;continue;}
                if(b>=230*l){
                    printf("S %u %u %u %u %u\n",m,b,a,l,d);
                    leftover++;
                    continue;
                }
            }
            Pair z=path_pair(m,b,a,l,9,0);
            if(good(z.side[0])&&good(z.side[1])&&z.side[0].fee+z.side[1].fee<=38800){
                solved++;continue;
            }
            printf("R %u %u %u %u %u %u %u %u\n",m,b,a,l,
                    z.side[0].fee,z.side[0].fixed,z.side[1].fee,z.side[1].fixed);
            leftover++;
        }
    }
    ck(solved+leftover==total);
    printf("Summary %u %llu %llu %llu %llu %llu %llu %llu\n",
           part,small,n,all,total,vol,solved,leftover);
}
int main(int argc,char **argv){
    ck(sizeof(U)==4&&sizeof(int)==4&&sizeof(S)==8&&sizeof(V)==8);
    if(argc==2){
        U part=atoi(argv[1]);ck(part<END/PART);scan(part);
        return 0;
    }
    ck(argc==3);
    U bits=atoi(argv[1]),pad=atoi(argv[2]);
    ck(bits>=8&&bits<=11&&pad<=60);
    for(;;){
        U m,b,a,l;
        int n=scanf("%u%u%u%u",&m,&b,&a,&l);
        if(n<0)break;
        ck(n==4&&a>0&&a<m&&m<b&&b>=BASE&&b<END&&l>0&&l<=b);
        Pair z=path_pair(m,b,a,l,bits,pad);
        Direction x=z.side[0],y=z.side[1];
        printf("%u %u %u %u %u %u %u\n",z.d,x.fee,x.fixed,x.rate,y.fee,y.fixed,y.rate);
    }
    return 0;
}
