/* Cyclic blocks for the digital river comparison. C11. */
#include "phase_orbits.h"
#include "poisson_bound.h"

enum {B=4194304, BITS=10, K=1<<BITS, R=1<<20,
      MAXN=16384, MAXB=4096, LIMIT=56, CYCLE=15200, FAST=19900, FIX=3000};
typedef struct { S pos,neg; } Pair;
typedef struct { U fee,fixed,fast; } Charges;
static Pair scores[MAXB];
static U hist[K];

/* The high bit of each of the 16 fractions is exact, its bin is
 * a lower estimate with an additional error <2^-25. */
static inline Pair flat(U m,U *x,U n,V mult){
    U z=*x;
    for(U i=0;i<n/16;i++){
        V v=mult*z;
#define HIT(j) hist[(v>>(63-BITS-(j)))&(K-1)]++
        HIT(0); HIT(1); HIT(2); HIT(3); HIT(4); HIT(5); HIT(6); HIT(7);
        HIT(8); HIT(9); HIT(10); HIT(11); HIT(12); HIT(13); HIT(14); HIT(15);
#undef HIT
        z=(z<<16)-m*(U)(v>>47);
    }
    for(U i=0;i<n%16;i++){
        hist[(z*mult)>>(63-BITS)]++;
        z=z*2-(z*2>=m?m:0);
    }
    U a=0,d=0,f=0,h=0;
    for(U j=0;j<K;j++){
        U c=(j+1)*n;
        d=c>f+d?c-f:d;
        f+=K*hist[j];hist[j]=0;
        c=j*n;a=f>c+a?f-c:a;
        if(j+1==K/2)h=f/K;
    }
    ck(f==K*n && z && z<m);
    S mean=((S)n-2*(S)h)*(R/2)+((S)z-*x)*R/m;
    *x=z;
    S pad=1+(n+31)/32;
    Pair out={(S)a*(R/K)+mean+pad,(S)d*(R/K)-mean+pad};
    return out;
}

static Charges charge(U m,U b,U start,U ell,U length){
    U t=(ell+length/2)/length;
    if(!t)t=1;
    U base=ell/t,extra=ell%t,n=base+(extra!=0);
    ck(t<=MAXB&&n<=MAXN&&m<2*B&&m>1&&b>=B&&b<2*B);
    S pos=0,neg=0,peak=0;
    U x=start;
    V mult=(1ull<<63)/m;
    for(U j=0;j<t;j++){
        U s=base+(j<extra);
        Pair p=flat(m,&x,s,mult);
        ck(p.pos>=0&&p.neg>=0&&p.pos<=2ll*s*R&&p.neg<=2ll*s*R);
        peak=high(peak,high(p.pos,p.neg));
        scores[j]=p;pos+=p.pos;neg+=p.neg;
    }
    ck(x==start);
    S r=up(pos,ell),q=up(neg,ell);
    S xp=0,xn=0,up0=0,dn0=0,up1=0,dn1=0;
    for(U j=0;j<t;j++){
        U s=base+(j<extra);
        xp+=scores[j].pos-r*s;xn+=scores[j].neg-q*s;
        up0=high(up0,xp);dn0=low(dn0,xp);
        up1=high(up1,xn);dn1=low(dn1,xn);
    }
    ck(xp<=0&&xn<=0);
    S range=high(up0-dn0,up1-dn1);
    V rate=high(r,q),move=up((V)457*n*R,200*b);
    V end=range+(V)n*(R/2)+peak;
    V fixed=up(end+n*move,b);
    V fee=up((rate+move+fixed)*1000000,R);
    V fast=up((rate*100+202*up(end,b))*10000,R);
    ck(fee<100000000&&fixed<100*R&&fast<100000000);
    Charges c={(U)fee,(U)up(fixed*1000000,R),(U)fast};
    return c;
}
static int pass(Charges c){return c.fee<=CYCLE&&c.fixed<=FIX;}

typedef struct{V vol; U n,orbits,seen,next,maxfee,maxend,maxfast;} Row;
/* mode 0 keeps the original calculation, 1 applies the analytic test,
 * and 2 counts both sets without reading any phase sequence. */
static void scan(U lo,U hi,U mode){
    start(hi);
    Row info[4]={0};
    for(U f=1;f<4;f++){
        Row *r=info+f;
        U skipped=0,cycles=0,reps=0,matched=0;
        V phases=0,matched_phases=0;
        for(U m=((lo+f-2)/f)|1;m<=(hi-2)/f;m+=2){
            U b=f*m+1;
            ck(lo<=b&&b<hi);
            if((V)m*4*B<=(V)b*b)continue;
            Mod md=init(m);
            if(LIMIT*md.ell<=b)continue;
            U t=md.phi/md.ell;
            ck(t>=1&&t<LIMIT&&t*md.ell==md.phi);
            U reflect=md.ell%2||power(2,md.ell/2,m)!=m-1;
            r->n++;r->orbits+=t;
            ck(!reflect || !(t&1));
            U reps_here=t/(1+reflect);
            int method=mode?po_accept(md,b,f):0;
            if(method){
                if(method==2){matched++;matched_phases+=(V)md.ell*reps_here;}
                skipped++;cycles+=t;reps+=reps_here;
                phases+=(V)md.ell*reps_here;
                continue;
            }
            if(mode==2){
                r->seen+=reps_here;r->vol+=(V)md.ell*reps_here;
                continue;
            }
            U codes[LIMIT],seen=0;
            for(U a=1;seen<t;a+=2){
                ck(a<m);
                if(gcdx(a,m)>1)continue;
                U c=orbit_code(&md,a),j=0;
                while(j<seen && codes[j]!=c)j++;
                if(j<seen)continue;
                codes[seen++]=c;
                if(reflect){
                    ck(seen<t);
                    U k=orbit_code(&md,m-a);
                    for(U h=0;h<seen;h++)ck(codes[h]!=k);
                    codes[seen++]=k;
                }
                Charges costs;
                costs=charge(m,b,a,md.ell,6200);
                r->seen++;r->vol+=md.ell;
                if(!pass(costs)||costs.fast>FAST){
                    r->next++;
                    printf("next %u %u %u %u %u %u %u\n",b,m,a,md.ell,costs.fee,costs.fixed,costs.fast);
                }
                r->maxfee=high(r->maxfee,costs.fee);
                r->maxend=high(r->maxend,costs.fixed);
                r->maxfast=high(r->maxfast,costs.fast);
            }
        }
        printf("%u %u %u %u %llu",f,r->n,r->orbits,r->seen,r->vol);
        printf(" %u",r->next);
        printf(" %u %u %u",r->maxfee,r->maxend,r->maxfast);
        if(mode)printf(" %u %u %u %llu %u %llu",skipped,cycles,reps,phases,matched,matched_phases);
        printf("\n");
    }
}

static int cmp(const void *a,const void *b){
    return (int)*(const U*)a-(int)*(const U*)b;
}
static void audit(void){
    U count=0;
    U den[]={3,13,59,241,1033,19757,1398101,2099601,4197725,8388607};
    for(U j=0;j<sizeof(den)/sizeof(*den);j++){
        U m=den[j];
        V mult=(1ull<<63)/m;
        for(U n=1;n<=MAXN;n+=n<80?1:193){
            U x=1+(n*91)%(m-1),z=x;
            Pair p=flat(m,&z,n,mult);
            static U ref[MAXN];
            V total=0;
            for(U i=0;i<n;i++){
                total+=x;
                ref[i]=x;
                x=2*x%m;
            }
            qsort(ref,n,sizeof(U),cmp);
            S a=0,d=0;
            for(U i=0;i<n;i++){
                a=high(a,(S)(i+1)*m-(S)n*ref[i]);
                d=high(d,(S)n*ref[i]-(S)i*m);
            }
            S bias=(S)total*R-(S)n*(R/2)*m;
            ck(x==z);
            ck(p.pos*m>=bias+a*R && p.neg*m>=-bias+d*R);
            count++;
        }
    }
    printf("%u\n",count);
}
int main(int argc,char **argv){
    ck(sizeof(U)==4&&sizeof(V)==8&&sizeof(S)==8);
    if(argc==1){audit();return 0;}
    if(argc==5){
        U b=atoi(argv[1]),m=atoi(argv[2]),a=atoi(argv[3]),l=atoi(argv[4]);
        ck(0<a&&a<m&&m>1&&m<2*B&&l>0&&l<=m&&b>=B&&b<2*B);
        Charges c=charge(m,b,a,l,6200);
        printf("%u %u %u\n",c.fee,c.fixed,c.fast);
        return 0;
    }
    ck(argc==2||argc==3);
    U mode=argc==2?0:atoi(argv[2]);ck(mode<=2);
    U part=atoi(argv[1]);ck(part<128);
    U lo=B+part*(B/128);
    scan(lo,lo+B/128,mode);
    return 0;
}
