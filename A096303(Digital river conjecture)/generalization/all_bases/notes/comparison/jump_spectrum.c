/* Integer lattice bounds for JumpSpectrum.md (C11, GCC or Clang).
 * The first three sums use the clipped primitive, its derivative, and
 * a restricted derivative. The other sums bound end values and jumps.
 */
#ifdef NO_HEADERS
int printf(const char*,...);
int scanf(const char*,...);
int atoi(const char*);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef unsigned long long U;
typedef unsigned int I;
enum { N=4096, D=4096, S=131072, F=6, ANG=24, BINS=47, MASK=32 };
typedef struct { U v[F]; } Vector;
typedef struct { U p,q,j,z,w; } Data;
static Vector bounds[MASK][BINS][ANG];
static I W[N+1], L[N+1], M[N+1], C[N+1], I0[N+1], H[N+1], G1[N+1], G2[N+1], ma[N+1], logs[1024];
static U SQ[N+1];
static void check(int ok){ if(!ok){printf("invalid calculation\n");exit(3);} }
static U up(U x,U y) {return x/y + (x%y!=0);}
static U square(U x){return x*x;}
static U isqrt(U x){
    U lo=0, hi=1ULL<<20;
    while(lo+1<hi){U mid=(lo+hi)/2;if(mid*mid>x)hi=mid;else lo=mid;}
    return lo;
}
static void logarithms(void) {
    logs[0]=0;
    for(I i=1;i<1024;i++)logs[i]=logs[i-1]+S/(1024+i);
}
/* Lower bound on 2^17 times the logarithm, with error below 1450. */
static inline I ln_lo(I a){
    I j=31-__builtin_clz(a);
    I at=j>=10?(a>>(j-10)):(a<<(10-j));
    return 90852*j+logs[at-1024];
}
static inline I ln_ratio(I a,I b){
    if(a<=b)return 0;
    return ln_lo(a)-ln_lo(b)+1450;
}
/* First point and the decreasing integral for the jump kernel. */
static inline U tail_jump(U d,U r,U R,U G){
    U first,integral;
    if(d<=G){
        first=up(S*R,d);
        integral=ln_ratio(2*G,d);
    }else{
        first=up(S*R*G,d*(d+G));
        integral=ln_ratio(d+G,d);
        U w=up(S*G,d);
        if(w<integral)integral=w;
    }
    return first+up(R*integral,r);
}
static inline U removed_jump(U d,U R,U G){
    if(!G)return 0;
    return d<=R?S:d<=G?S*R/d:S*R*G/(d*(d+G));
}
/* The side starting at distance d in mesh units, at spacing r. */
static inline void side(Data *a,U d,U r,I i,U g,U limit){
    U h=M[i], c=C[i], n=(h>=d?(h-d)/r+1:0), u=(c>=d?(c-d)/r+1:0);
    if(u){
        U t=u*d*d;
        if(u>1)t+=d*r*u*(u-1)+r*r*(u*(u-1)*(2*u-1)/6);
        a->p+=u*S-3*g*t/(128*i);
        a->q+=3*u*S;
        d+=u*r;
    }
    if(n>u){
        U v=n-u;
        a->p+=v*S-S*(v*d+r*(v*(v-1)/2))/(h+1);
        U skip=I0[i]>=d?(I0[i]-d)/r+1:0;
        a->q+=(v-skip)*S;
        d+=v*r;
    }
    U h2=SQ[i];
    a->q+=up(h2,g*square(d))+up(h2,g*square(d+r))+up(2*h2,g*r*(2*d+3*r));
    /* The other three kernels are one on the central interval. */
    U R=h+1;
    a->j+=n*S+up(S*R,d)+up(S*R,d+r)+up(R*(ln_ratio(limit,d+r)+S/2),r);
    if(G1[i]) {
        a->z+=n*S+tail_jump(d,r,R,G1[i]);
        a->w+=n*S+tail_jump(d,r,R,G2[i]);
    }
}
static inline Data kernels(U left,U right,U r,I i,U g) {
    U h=M[i];
    U first=(left+r-1)/r, last=right/r, n=last+1-first;
    Data a={n*S,n*S*3,n*S,n*S,n*S};
    U limit=H[i]+right;
    /* Use the angular interval on the contracted lattice. */
    side(&a,(last+1)*r-right,r,i,g,limit);
    side(&a,left+r-first*r,r,i,g,limit);
    /* v=0 is absent in the time transform. */
    if(left<=h) {
        if(left<=C[i]){
            a.p-=S-up(3*g*left*left,128*i);
            a.q-=3*S;
        } else {
            a.p-=S-up(S*left,h);
            if(left>I0[i])a.q-=S;
        }
        a.j-=S;
    }else{
        a.q-=SQ[i]/(g*left*left);
        a.j-=S*h/left;
    }
    if(G1[i]){
        a.z-=removed_jump(left,h,G1[i]);
        a.w-=removed_jump(left,h,G2[i]);
    }else a.z=a.w=0;
    return a;
}

/* A word contributes to exclusion E precisely when E and its prime
   divisibility mask are disjoint. Sum over subsets of the complement. */
static void exclusions(Vector *sums,I nmask) {
    for(I p=1;p<nmask;p*=2)
        for(I h=0;h<nmask;h++)if(h&p)
            for(I f=0;f<F;f++)sums[h].v[f]+=sums[h-p].v[f];
    for(I h=0;h<nmask/2;h++){
        Vector tmp=sums[h];
        sums[h]=sums[nmask-1-h];
        sums[nmask-1-h]=tmp;
    }
}
static void check_exclusions(void) {
    for(I n=1;n<=MASK;n*=2)for(I i=0;i<n;i++){
        Vector sums[MASK]={0};
        for(I f=0;f<F;f++)sums[i].v[f]=f+1;
        exclusions(sums,n);
        for(I e=0;e<n;e++)for(I f=0;f<F;f++)
            check(sums[e].v[f]==((i&e)?0:f+1));
    }
}
static void scan(I g, I endk, I rate,I step,I begin,I end,I nmask) {
    I bin=0;
    U cap=48*D, edge=D/4;
    for(U r=D/4,idx=0;r<cap;idx++){
        U hi=up(r*(rate+1),rate);
        while(hi>=up(edge*9,8)){edge=up(edge*9,8);++bin;}
        check(bin<BINS);
        if(idx<begin||idx>=end){r=hi;continue;}
        Vector peaks[MASK]={0};
        for(I l=0;l<ANG;l++){
            for(I t=l*D/8;t<(l+1)*D/8;t+=step){
                Vector sums[MASK]={0};
                for(I i=1;i<=endk/g;i++) {
                    if(!W[i])continue;
                    Data a=kernels((U)i*t,(U)i*(t+step),r,i,g);
                    U *v=sums[ma[i]].v;
                    v[0]+=W[i]*a.p;
                    v[1]+=W[i]*a.q;
                    if(i*g<25)v[2]+=W[i]*a.q;
                    v[3]+=L[i]*a.j;
                    v[4]+=L[i]*a.z;
                    v[5]+=L[i]*a.w;
                }
                exclusions(sums,nmask);
                for(I h=0;h<nmask;h++)for(I f=0;f<F;f++){
                    U s=sums[h].v[f]; if(s>peaks[h].v[f])peaks[h].v[f]=s;
                }
            }
            /* Each angular endpoint includes all earlier intervals. */
            for(I h=0;h<nmask;h++)for(I f=0;f<F;f++){
                U q=peaks[h].v[f];
                check(q<1ULL<<54);
                /* Weights 2^25, kernels 2^17, spacing 2^12, output 2^19. */
                U y=up(up(q,1ULL<<17)*hi,1ULL<<18);
                if(y>bounds[h][bin][l].v[f])bounds[h][bin][l].v[f]=y;
            }
        }
        r=hi;
    }
}
int main(int argc,char **argv){
    check(sizeof(U)==8 && sizeof(I)==4);
    check_exclusions();
    if(argc==1){printf("1365 masks passed\n");return 0;}
    check(argc==8);
    I g=atoi(argv[1]),kmax=atoi(argv[2]), rate=atoi(argv[3]), step=atoi(argv[4]);
    I begin=atoi(argv[5]),end=atoi(argv[6]),nmask=atoi(argv[7]);
    check(1<=g && g<=kmax && kmax==N && rate==128 && step==4);
    check(begin<end&&(nmask==1||nmask==2||nmask==4||nmask==8||nmask==16||nmask==32));
    logarithms();
    I rest=g;
    for(I p=3;p<=13;p+=2)while(rest%p==0)rest/=p;
    for(I i=1;i<=kmax/g;i++){
        check(scanf("%u%u",&W[i],&L[i])==2);
        check(W[i]<=(1u<<25)/i+1&&L[i]<=W[i]+1);
        M[i]=isqrt(((U)i<<24)/g);
        SQ[i]=(U)i<<41;
        C[i]=M[i]/3;
        U edge=rest==1 ? (U)M[i]*1024*rate/(1025*rate+1024) : 0;
        I0[i]=edge>i*step?edge-i*step:0;
        H[i]=up((U)5800*D,g);
        if(g*i>=25){
            G1[i]=up((U)i*D*8,11);
            G2[i]=up((U)i*D,2);
        }
        ma[i]=(i%3==0)+2*(i%5==0)+4*(i%7==0)+8*(i%11==0)+16*(i%13==0);
        ma[i]&=nmask-1;
    }
    scan(g,kmax,rate,step,begin,end,nmask);
    printf("%u %u %u %u\n",g,begin,end,nmask);
    for(I h=0;h<nmask;h++)for(I q=0;q<BINS;q++)for(I e=0;e<ANG;e++){
        for(I f=0;f<F;f++)printf("%llu ",bounds[h][q][e].v[f]);
        printf("\n");
    }
    return 0;
}
