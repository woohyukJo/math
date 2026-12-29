/* Integer bounds for the two kernels of ClippedFrequencies.
 * Based on frequency_grid.c. The second kernel has a gap.
 * See ClippedFrequencies.md for the rounding and range checks.
 */
#ifdef NO_HEADERS
int printf(const char *, ...);
int scanf(const char *, ...);
int atoi(const char *);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef unsigned long long U;
enum { N = 4096, D = 4096, SCALE = 1048576, LIMITS = 10, HEIGHTS = 10 };
static const U SAFE = 1ULL << 59;
static U w[N+1], root[N+1], sample[N+1], cutoff[N+1];
static const int edge8[HEIGHTS+1] = {0, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16};
static U a1[LIMITS][HEIGHTS], a2[LIMITS][HEIGHTS];
static void require(int ok) { if (!ok) { printf("bound failure\n"); exit(1); } }
static U quo_up(U a,U b) { return a/b + (a%b != 0); }
static U sq(U v) { return v*v; }
static U isqrt(U x) {
    U lo=0, hi=1ULL<<20;
    while (hi>lo+1) {
        U m=(lo+hi)/2;
        if (m*m>x) hi=m; else lo=m;
    }
    return lo;
}

/* Sum over the distances d, d+r, ... on one side. */
static inline void side(U d,U r,U j,U g,U *p,U *q){
    /* Use the quadratic part through M/3, then the linear part to M.
     * Only a certified interior of the intervening gap can be omitted. */
    U M=root[j], sum=0;
    U inner=M/3;
    U k=(inner>=d ? (inner-d)/r+1 : 0);
    U n=(M>=d ? (M-d)/r+1 : 0);
    if(k){
        sum=k*sq(d);
        if(k>1)sum+=d*r*k*(k-1)+sq(r)*(k*(k-1)*(2*k-1)/6);
        *p+=k*SCALE-3*g*sum/(16*j);
        *q+=3*k*SCALE;
        d+=k*r;
    }
    if(n>k){
        U left=n-k;
        *p+=left*SCALE-SCALE*(left*d+r*(left*(left-1)/2))/(M+1);
        U omit=(cutoff[j]>=d ? (cutoff[j]-d)/r+1 : 0);
        *q+=(left-omit)*SCALE;
        d+=left*r;
    }
    U h=sample[j];
    U tail=quo_up(h,g*sq(d));
    d+=r;
    tail+=quo_up(h,g*sq(d));
    d+=r;
    /* Integral rule for convex x^(-2). */
    tail+=quo_up(2*h,g*r*(2*d-r));
    *q+=tail;
}
static void scan(int G,int rate,int steps,int begin,int end) {
    U g=(U)G;
    int J=N/G;
    U r=D/4,cap=128ULL*D;
    for (int k=0; r<cap; ++k) {
        U upper=quo_up(r*(rate+1),rate);
        if (k<begin || k>=end){r=upper;continue;}
        /* h1,h2 carry the earlier angular ranges into each larger one. */
        U h1=0,h2=0;
        int index=0;
        while(index+1<LIMITS && ((U)D<<index)<=2*upper)++index;
        /* For each t between t0 and t0+steps use the distance to that interval. */
        for(int h=0;h<HEIGHTS;h++){
            for(int t0=edge8[h]*D/8;t0<edge8[h+1]*D/8;t0+=steps){
                U p=0,q=0;
                for(int i=1;i<=J;i++){
                    if(!w[i]) continue;
                    U j=i,l=j*t0,rr=j*(t0+steps);
                    U left = l ? (l-1)/r+1 : 0, right=rr/r;
                    U cnt=right+1-left;
                    U y1=cnt*SCALE,y2=3*cnt*SCALE;
                    side((right+1)*r-rr,r,j,g,&y1,&y2);
                    side(l+r-left*r,r,j,g,&y1,&y2);
                    /* Remove the term v=0, at distance l. */
                    if(l<=root[i]){
                        if(l<=root[i]/3) {
                            y1-=SCALE-quo_up(3*g*sq(l),16*j);
                            y2-=3*SCALE;
                        } else {
                            y1-=SCALE-quo_up(SCALE*l,root[i]);
                            if(l>cutoff[i])y2-=SCALE;
                        }
                    }else{
                        y2-=sample[i]/(g*sq(l));
                    }
                    p+=y1*w[i];
                    q+=y2*w[i];
                    require(p<SAFE && q<SAFE);
                }
                if(p>h1)h1=p;
                if(q>h2)h2=q;
            }
            /* Output scale 2^20: ceil(P/2^24)*upper/2^17.
             * Input weights in units 2^-29, kernels in units 2^-20. */
            U val1=quo_up(quo_up(h1,1ULL<<24)*upper,1ULL<<17);
            U val2=quo_up(quo_up(h2,1ULL<<24)*upper,1ULL<<17);
            if(a1[index][h]<val1)a1[index][h]=val1;
            if(a2[index][h]<val2)a2[index][h]=val2;
        }
        r=upper;
    }
}
int main(int argc,char**argv){
    require(sizeof(U)>=8 && argc==7);
    int g=atoi(argv[1]),rate=atoi(argv[2]),steps=atoi(argv[3]),mask=atoi(argv[4]);
    int begin=atoi(argv[5]),end=atoi(argv[6]);
    require(g>=1 && g<=N && rate==96 && steps==8 && 0<=begin && begin<end);
    require(mask==1 || mask==3 || mask==5 || mask==15 || mask==7 || mask==21 || mask==35 || mask==105);
    int rest=g;
    for(int p=3;p<=7;p+=2)while(rest%p==0)rest/=p;
    for(int i=1;i<=N/g;i++){
        require(scanf("%llu",&w[i])==1);
        require(w[i]<=(1ULL<<29)/i+1);
        if((mask%7==0 && i%7==0) || (mask%3==0 && i%3==0)||(mask%5==0 && i%5==0))w[i]=0;
        sample[i]=(U)i<<44;
        root[i]=isqrt(((U)i<<24)/g);
        /* Exact g for divisors supported on 3,5,7. */
        U edge=(rest==1 ? root[i]*988/1000 : 0);
        cutoff[i]=(edge>(U)i*steps ? edge-i*steps : 0);
    }
    scan(g,rate,steps,begin,end);
    printf("%d %d %d %d\n",g,mask,begin,end);
    for(int z=0;z<LIMITS;z++){
        for(int h=0;h<HEIGHTS;h++)printf("%llu %llu ",a1[z][h],a2[z][h]);
        printf("\n");
    }
    return 0;
}
