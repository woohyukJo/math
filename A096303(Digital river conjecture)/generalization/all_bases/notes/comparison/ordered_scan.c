/* Least-base scan for the ordered phase estimates. C11.
 * Usage: ordered_scan part, part = 0,...,255. No argument runs the audit.
 * The checker applies further estimates to lines starting with R or S. */
#include "orbit_products.h"

enum {B=262144, END=4194304, WIDTH=16384, MAXK=512, MAXT=2304, CAP=6000};
static U hist[MAXK],reps[CAP];
static int p[2][MAXK+2],n[2][MAXK+2];
static S top[MAXT][2],bot[MAXT][2];
static inline int ma(int a,int b){return a>b?a:b;}
static inline int mi(int a,int b){return a<b?a:b;}
static inline int adjacent(const int *v){return ma(v[0],ma(v[1],v[2]));}
typedef struct {U fee,fixed;} Score;

/* Flat field. Store only the signed prefix counts in the grid update.
 * The centering from the leading bits telescopes over a cycle. */
static inline Score moving(U m,U b,U a,U l,U bits){
    U K=1u<<bits;
    ck(bits==8 || bits==9);
    ck((V)l*K<=(1ull<<31));
    U target=5*b/(18*K);
    U count=(l+target-1)/target;
    U s=l/count,r=l%count,L=s+(r!=0);
    ck(count<=MAXT&&L<=target&&L>0);
    for(U k=0;k<K;k++)p[0][k+1]=n[0][k+1]=0;
    U x=a;
    int A=0,peak=0;
    for(U j=0;j<count;j++){
        U len=s+(j<r);
        x=binary_windows(m,x,len,bits,hist);
        int *pp=p[j&1],*nn=n[j&1],*po=p[(j+1)&1]+1,*no=n[(j+1)&1]+1;
        pp[0]=pp[K];nn[0]=nn[K];pp[K+1]=pp[1];nn[K+1]=nn[1];
        int cell[MAXK],u=0;
        for(U k=0;k<K;k++){
            cell[k]=u;
            u+=(int)(hist[k]*K)-(int)len;
            hist[k]=0;
        }
        ck(u==0);
        int mid=cell[K/2];
        A-=mid;
        int tp=-2147483647,bp=2147483647,tn=tp,bn=bp,da=0,db=0;
        for(U k=0;k<K;k++){
            da=ma(da,cell[k]);db=mi(db,cell[k]);
            po[k]=adjacent(pp+k)+cell[k];
            no[k]=adjacent(nn+k)-cell[k];
            tp=ma(tp,po[k]);bp=mi(bp,po[k]);tn=ma(tn,no[k]);bn=mi(bn,no[k]);
        }
        peak=ma(peak,ma(da-mid,mid-db));
        top[j][0]=(S)tp+A;bot[j][0]=(S)bp+A;
        top[j][1]=(S)tn-A;bot[j][1]=(S)bn-A;
    }
    ck(x==a);
    S r0=0,E=0;
    for(U i=0;i<2;i++){
        S end=top[count-1][i];
        ck(end>=0);
        S h=0,g=0;
        for(U j=0;j<count;j++){
            S d=(j+1)*s+low(j+1,r);
            h=high(h,(S)top[j][i]*l-end*d);
            g=low(g,(S)bot[j][i]*l-end*d);
        }
        E=high(E,h-g);
        r0=high(r0,end);
    }
    V e=up(E,(V)l*K)+2;
    V d=up((U)peak+L,K)+1;
    V v=up((V)L*18*1000000,10*b);
    V U0=up((e+d+(L+1)/2)*1000000+L*v,b);
    V rate=up((r0+l)*1000000,(V)l*K);
    Score out={(U)(rate+U0+v),(U)U0};
    return out;
}

static U full(U m,U a,U l){
    enum {K=128};
    U x=binary_windows(m,a,l,7,hist);
    ck(x==a);
    int u=0,A=0,C=0,D=0;
    for(U k=0;k<K;k++){
        C=ma(C,u);D=mi(D,u);
        if(k==K/2)A=-u;
        u+=(int)(hist[k]*K)-(int)l;
        hist[k]=0;
    }
    ck(u==0);
    return (U)up((ma(C+A,-D-A)+(V)l)*1000000,(V)l*K);
}

typedef struct {V mods,orbits,seen,phases,extra; U peak; } Row;
static const U edge[]={1,320,400,500,800,1200,1800,2600,6000};
static const U ceiling[]={15200,110000,150000,190000,245000,300000,340000,370000};
static void run(U idx){
    U lo=idx*WIDTH,hi=lo+WIDTH;
    start(hi);
    Row rows[8]={0};
    V omitted=0;
    for(U m=lo+1;m<hi;m+=2){
        if(m<3||m+1>=END)continue;
        Mod md=init(m);
        U b=1+((B+m-2)/m)*m;
        ck(b>=B&&b<B+m&&b<END);
        U P=b/md.ell;
        if(P>=CAP){omitted++;continue;}
        U i=0;
        while(P>=edge[i+1])i++;
        Row *r=rows+i;
        U size=representatives(&md,reps,CAP);
        r->mods++;r->orbits+=md.phi/md.ell;
        r->seen+=size;r->phases+=(V)size*md.ell;
        for(U j=0;j<size;j++){
            U a=reps[j];
            ck(a>0&&a<m);
            if(i==0){
                Score d=b<524288?moving(m,b,a,md.ell,9):moving(m,b,a,md.ell,8);
                if(d.fee>ceiling[0]||d.fixed>3000){
                    printf("R %u %u %u %u %u %u\n",m,b,a,md.ell,d.fee,d.fixed);
                    r->extra++;
                }else r->peak=(U)high(r->peak,d.fee);
            }else{
                U d=full(m,a,md.ell);
                if(d>ceiling[i]){
                    printf("S %u %u %u %u %u\n",m,b,a,md.ell,d);
                    r->extra++;
                }else r->peak=(U)high(r->peak,d);
            }
        }
    }
    printf("Part %u %llu\n",idx,omitted);
    for(U j=0;j<8;j++){
        Row *r=rows+j;
        printf("Row %u %llu %llu %llu %llu %llu %u\n",edge[j],r->mods,
                 r->orbits,r->seen,r->phases,r->extra,r->peak);
    }
}

static void audit(void){
    start(END);
    U trials=0;
    for(U m=3;m<=4095;m+=2){
        Mod md=init(m);
        U size=representatives(&md,reps,CAP);
        U seen[4096]={0};
        for(U i=0;i<size;i++){
            U a=reps[i],x=a;
            ck(x>0&&x<m&&!seen[x]&&gcdx(x,m)==1);
            for(U j=0;j<md.ell;j++){
                seen[x]=seen[m-x]=1;
                x=2*x%m;
            }
            ck(x==a);
        }
        for(U i=1;i<m;i++)ck(seen[i]==(gcdx(i,m)==1));
        trials+=size;
    }
    const U vals[]={263169,266049,527197,1048949,2100489,3999953,4194303};
    for(U i=0;i<sizeof(vals)/sizeof(*vals);i++){
        U m=vals[i];
        Mod md=init(m);
        for(U h=1;h<=21;h++){
            U data[2048]={0};
            U bits=4+(h%8),K=1u<<bits;
            U count=h<16?2*h:md.ell;
            U x=binary_windows(m,1,count,bits,data),y=1;
            for(U j=0;j<count;j++){
                U k=(V)y*K/m;
                ck(data[k]>0);data[k]--;
                y=y*2%m;
            }
            ck(x==y);
        }
    }
    printf("checked %u representatives\n",trials);
}


/* Common coverage of [2^18,2^23). The second argument is 1 for the
 * comparison, 2 for counting, 3 for the full denominators alone. */
#include "band_bound.h"
typedef struct {
    V mods,orbits,seen,volume,extra;
    U height;
} JointRow;

/* For a given modulus the analytic coverage is an upper interval. */
static int period_cover(U b,U ell){
    return (V)b>=(V)BAND_CAP*ell || (b>=2097152 && (V)b>=48ull*ell);
}

static void joint_run(U idx,U mode){
    const U lo=idx*WIDTH,hi=lo+WIDTH;
    ck(hi<=BAND_END && 1<=mode && mode<=3);
    JointRow all[8]={0};
    V high_counts[7]={0};
    band_input();
    start(hi);
    for(U m=lo+1;m<hi;m+=2){
        if(m<3||m+1>=BAND_END)continue;
        Mod md=init(m);
        if(m+1>=BAND_TAIL){
            /* For b>=2^22 only m=b-1 and b/ell<40 need testing. */
            U b=m+1;
            if((V)b>=40ull*md.ell){high_counts[5]++;continue;}
            U d=mean_bound(md,band_w,band_real);
            U how=band_proof(&md,b,d);
            if(!how){
                ck((V)5*md.ell<=b && (V)b<36ull*md.ell);
                printf("T %u %u %u\n",m,b,md.ell);
                how=6;
            }
            high_counts[how]++;
            continue;
        }
        if(mode==3)continue;

        U first=1+(U)up(BAND_BASE-1,m)*m;
        U d=period_cover(first,md.ell)?0:mean_bound(md,band_w,band_real);
        /* Below the cut use just the least radix that needs the list. */
        U b=first;
        U method=0;
        if(period_cover(b,md.ell))method=5;
        else{
            for(;b<BAND_TAIL&&!period_cover(b,md.ell);b+=m){
                U how=band_proof(&md,b,d);
                if(!how){method=0;break;}
                if(how>method)method=how;
            }
            if(!method)method=320*md.ell<=b?6:7;
        }
        ck(method>=1 && method<=7);
        U t=md.phi/md.ell;
        U fac=(md.ell%2==0&&power(2,md.ell/2,m)==m-1)?1:2;
        ck(t%fac==0);
        U size=t/fac;
        JointRow *r=all+method;
        r->mods++;r->orbits+=t;r->seen+=size;r->volume+=(V)size*md.ell;
        if(mode==2||method<6)continue;
        ck(b>=first && b<BAND_TAIL && size<BAND_CAP);
        ck(representatives(&md,reps,BAND_CAP)==size);
        for(U j=0;j<size;j++){
            U a=reps[j];ck(a>0&&a<m);
            if(method==6){
                U d=full(m,a,md.ell);
                for(U c=b;c<BAND_TAIL&&!period_cover(c,md.ell);c+=m){
                    if(!band_period(band_data(c,md.ell),d)){
                        printf("S %u %u %u %u %u %u\n",m,b,a,md.ell,d,c);
                        r->extra++;break;
                    }
                }
                if(d>r->height)r->height=d;
            }else{
                Score c=moving(m,b,a,md.ell,b<524288?9:8);
                if(c.fee>15600||c.fixed>3000){
                    printf("R %u %u %u %u %u %u\n",m,b,a,md.ell,c.fee,c.fixed);
                    r->extra++;
                }else if(c.fee>r->height)r->height=c.fee;
            }
        }
    }
    printf("Joint %u\n",idx);
    printf("High");
    for(U i=1;i<=6;i++)printf(" %llu",high_counts[i]);
    printf("\n");
    for(U j=1;j<=7;j++){
        JointRow *r=all+j;
        printf("Band %u %llu %llu %llu %llu %llu %u\n",j,r->mods,r->orbits,
               r->seen,r->volume,r->extra,r->height);
    }
}

int main(int argc,char **argv){
    ck(sizeof(U)==4&&sizeof(int)==4&&sizeof(V)==8&&sizeof(S)==8);
    if(argc==1){audit();return 0;}
    if(argc==5){
        U m=atoi(argv[1]),b=atoi(argv[2]),a=atoi(argv[3]),l=atoi(argv[4]);
        ck(2<m&&m<b&&b<=END&&B<=b&&a>0&&a<m&&l>0&&l<=m);
        Score s=b<524288?moving(m,b,a,l,9):moving(m,b,a,l,8);
        printf("%u %u %u\n",s.fee,s.fixed,full(m,a,l));
        return 0;
    }
    if(argc==3){
        U part=atoi(argv[1]),mode=atoi(argv[2]);
        ck(part<BAND_END/WIDTH);
        joint_run(part,mode);
        return 0;
    }
    ck(argc==2);
    U idx=atoi(argv[1]);
    ck(idx<256);
    run(idx);
    return 0;
}
