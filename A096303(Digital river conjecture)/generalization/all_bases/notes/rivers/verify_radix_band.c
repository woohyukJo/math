/* Test actual strings of failures on full rotation orbits. */
#ifdef NO_HEADERS
int printf(const char *, ...);
int scanf(const char *, ...);
void exit(int);
int fflush(void *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
enum { MAX_B = 1024, CAP = 64 };
static int b, D, period, low, phase[MAX_B], sums[MAX_B*MAX_B];
static int saved[MAX_B][MAX_B];

static void require(int condition) {
    if (!condition) {
        printf("Invalid arithmetic or storage bound\n");
        exit(1);
    }
}

static int F(int v) {
    int square = b*b;
    require(0 <= v && v/square < square);
    return v + sums[v/square] + sums[v%square];
}

/* i is the phase immediately preceding the deadline tag. */
static int survives(int i, int a, int horizon) {
    int first[CAP], second[CAP], *curr = first, *next = second;
    int r = (a-1-phase[i]+D)%D, size = 0;
    for (int v = r; v <= D+a-1; v += D)
        if (F(v) <= D+a-1) curr[size++] = v;
    for (int j = 1; j <= horizon && size; ++j) {
        int count = 0;
        if (--i < 0) i = period-1;
        r = (a-1+j-phase[i]+D)%D;
        for (int p = 0; p < size; ++p) {
            int y = curr[p] + D + a + sums[j];
            require(y/(b*b) < b*b && (y-2*r)%D == 0);
            /* s(v) is in [0,4D] and congruent to r. */
            for (int digit = r; digit <= 4*D && digit <= y; digit += D) {
                int v = y-digit;
                if (F(v) != y) continue;
                require(v%D == r);
                /* A long list leaves the coefficient possible. */
                if (count >= CAP) return 1;
                next[count++] = v;
            }
        }
        int *tmp = curr;
        curr = next;
        next = tmp;
        size = count;
    }
    return size > 0;
}

static int possible(int i, int a, int horizon) {
    int *value = &saved[i][a];
    if (*value < 0) *value = survives(i,a,horizon);
    return *value;
}


static int G, floor_g, floor_a[MAX_B], ceiling_a[MAX_B];
static int pass(int i,int a,int h) {
    for(int j=i;j<period;j+=G)if(!possible(j,a,h))return 0;
    return 1;
}
static int longest(int h,int stop) {
    for(int i=0;i<period;i++)for(int a=floor_g;a<=low+3;++a)saved[i][a]=-1;
    int best=0;
    for(int s=0;s<G;++s) {
        int prev=floor_g;
        for(int j=0;j<2*G;j++){
            int i=(s+j)%G;
            int a=prev-1;
            if(a<floor_a[i])a=floor_a[i];
            for(;a<=ceiling_a[i];++a)
                if(pass(i,a,h)||pass(i,a+1,h))break;
            if(a>ceiling_a[i])break;
            if(j+1>best)best=j+1;
            if(best>=stop)return best;
            prev=a;
        }
    }
    return best;
}
/* With one option, return all coefficients at the longest horizon.
 * The caller determines which strings are possible. */
int main(int argc, char **argv) {
 int sets=argc==2;
 require(argc==1 || (sets && argv[1][0]=='s' && argv[1][1]=='e'
                     && argv[1][2]=='t' && argv[1][3]=='s' && argv[1][4]==0));
 int least;
 while(scanf("%d %d %d %d %d",&b,&least,&period,&G,&floor_g)==5) {
    require(128<=b && b<=MAX_B && 1<=G && G<=period && period<b && period%G==0);
    D=b-1;low=0;
    int d=least;
    for(int i=0;i<period;i++) {
        phase[i]=d;
        if(2*d<D&&d>low)low=d;
        d=2*d%D;
    }
    require(d==least && floor_g>=6 && floor_g<b && least>=1 && least<D);
    for(int t=0;t<b*b;t++)sums[t]=t/b+t%b;
    for(int i=0;i<G;i++){floor_a[i]=floor_g;ceiling_a[i]=low+2;}
    for(int i=0;i<period;i++){
       int d=phase[i],j=i%G;
       if(d<=low+2&&d>floor_a[j])floor_a[j]=d;
       if(d>low+2&&2*d-D+1<ceiling_a[j])ceiling_a[j]=2*d-D+1;
    }
    if(sets){
        int h=80*b;
        require(h<b*b);
        for(int i=0;i<period;i++)for(int a=floor_g;a<=low+3;a++)saved[i][a]=-1;
        printf("%d %d %d %d %d",b,least,period,G,h);
        for(int i=0;i<G;i++){
            int values[MAX_B],n=0;
            for(int a=floor_a[i];a<=ceiling_a[i];a++)
                if(pass(i,a,h)||pass(i,a+1,h))values[n++]=a;
            printf(" %d",n);
            for(int j=0;j<n;j++)printf(" %d",values[j]);
        }
        printf("\n");
        fflush(0);
        continue;
    }
    int js[]={0,b/2-2,3*b,10*b,40*b,80*b};
    int best=2*G, hor=0;
    for(int i=0;i<6;i++) {
        hor=js[i];best=longest(hor,2*G);
        if(!best)break;
    }
    /* One full successful lap would force every repetition. */
    if(best>=G && best<2*G)best=G-1;
    printf("%d %d %d %d %d %d",b,least,period,G,best+1,hor);
    /* First coefficient still possible at each index, or zero. */
    for(int i=0;i<G;i++){
        int a=floor_a[i];
        while(a<=ceiling_a[i]&&!pass(i,a,hor)&&!pass(i,a+1,hor))++a;
        printf(" %d",a>ceiling_a[i]?0:a);
    }
    printf("\n");
    fflush(0);
 }
 return 0;
}
