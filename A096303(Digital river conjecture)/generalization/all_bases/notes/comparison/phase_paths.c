/* Track the bins of the successive extrema on aligned phase blocks. */
#ifdef NO_HEADERS
int printf(const char*,...);
int scanf(const char*,...);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef unsigned int U;
typedef long long S;
static void ck(int v){if(!v)exit(9);}
static S max2(S x,S y){return x>y?x:y;}
static S min2(S x,S y){return x<y?x:y;}
static S up(S x,S y){ck(x>=0&&y>0);return x/y+(x%y!=0);}
enum {B=1<<22, N=10000, K=1024, R=1<<20};
static S lo[N][2],hi[N][2],v[2][2][K],acc[2][K];
static U cnt[K];
typedef struct{U fee,fixed,mean;} Score;
/* Each transition uses a symmetric interval on the circle. */
static Score grid(U b,U m,U a,U l,U target){
    U t=(l+target/2)/target;
    if(!t)t=1;
    U s=l/t,r=l%t,n=s+(r!=0);
    S unit=2ll*K*m,peak=0;
    U rad=(U)up(457ll*K*n,100*b);
    ck(n>0&&n<=4096&&t<=N&&rad>0&&rad<=8);
    for(U i=0;i<2;i++)for(U j=0;j<K;j++)v[0][i][j]=acc[i][j]=0;
    U x=a;
    for(U j=0;j<t;j++){
        U len=s+(j<r);
        S total=0;
        for(U i=0;i<len;i++){
            total+=x;
            cnt[(S)x*K/m]++;
            x=2*x%m;
        }
        S center=(2*total-(S)len*m)*K;
        U u=0;
        for(U k=0;k<K;k++){
            S pp=center+2ll*m*((S)(u+cnt[k])*K-(S)len*k);
            S nn=-center+2ll*m*((S)len*(k+1)-(S)u*K);
            peak=max2(peak,max2(pp,nn));
            u+=cnt[k];cnt[k]=0;
            for(U i=0;i<2;i++){
                S val=i?nn:pp;
                acc[i][k]+=val;
                S z=v[j&1][i][k];
                for(U h=1;h<=rad;h++){
                    z=max2(z,v[j&1][i][(k+h)%K]);
                    z=max2(z,v[j&1][i][(k+K-h)%K]);
                }
                z+=val;
                v[(j+1)&1][i][k]=z;
                if(k==0||z<lo[j][i])lo[j][i]=z;
                if(k==0||z>hi[j][i])hi[j][i]=z;
            }
        }
        ck(u==len);
    }
    ck(x==a);
    S highrate=0,range=0,full=0;
    for(U i=0;i<2;i++){
        S rate=up(hi[t-1][i],l);
        highrate=max2(highrate,rate);
        S top=0,bottom=0;
        for(U j=0;j<t;j++){
            S h=rate*((j+1)*s+min2(j+1,r));
            top=max2(top,hi[j][i]-h);
            bottom=min2(bottom,lo[j][i]-h);
        }
        range=max2(range,top-bottom);
        for(U k=0;k<K;k++)full=max2(full,acc[i][k]);
    }
    S move=up(457ll*n*R,200*b);
    S rate=up(highrate*R,unit);
    S end=up(range+peak,unit)+n/2+1+up(n*move,R);
    S fixed=up(end*R,b);
    S mean=up(up(full,l)*1000000,unit);
    Score out={(U)up((rate+move+fixed)*1000000,R),(U)up(fixed*1000000,R),(U)mean};
    return out;
}
int main(){
    ck(sizeof(U)==4&&sizeof(S)==8);
    U b,m,a,l,L;
    while(scanf("%u%u%u%u%u",&b,&m,&a,&l,&L)==5){
        ck(B<=b&&b<2*B&&0<a&&a<m&&m<b&&l>0&&l<=m);
        ck(L>=1024&&L<=3000);
        Score s=grid(b,m,a,l,L);
        printf("%u %u %u\n",s.fee,s.fixed,s.mean);
    }
}
