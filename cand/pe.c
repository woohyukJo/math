#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef long long ll;
static int s(ll x){return __builtin_popcountll(x);}
static int cmp(const void*a,const void*b){ll x=*(ll*)a,y=*(ll*)b; return (x>y)-(x<y);}
int main(int argc,char**argv){
  int k=atoi(argv[1]); int e=atoi(argv[2]); ll K=1LL<<k; ll U=1LL<<(K/2);
  ll lo=-4*K, hi=20*K; ll n=hi-lo+1+40; ll *y=malloc(n*sizeof(ll));
  ll c=0; for(ll x=lo;x<=hi;x++) y[c++]=x;
  
  n=c;
  for(ll t=U;t>=1;t--){
    for(ll i=0;i<n;i++){ll v=y[i]; y[i]= v>=0? v+s(v)-s(t-1) : v+K-s(-1-v)-s(t-1+e);}
    if((t&1023)==0 || t<64){ qsort(y,n,sizeof(ll),cmp); ll w=1; for(ll i=1;i<n;i++) if(y[i]!=y[w-1]) y[w++]=y[i]; n=w;
      if(n==1){ printf("K=%lld e=%d: collapsed by t=%lld (U=%lld) value=%lld\n",K,e,t,U,y[0]); 
        ll v=y[0]; for(ll u=t-1;u>=1;u--) v= v>=0? v+s(v)-s(u-1) : v+K-s(-1-v)-s(u-1+e); printf("  final %lld\n",v); return 0;} }
  }
  printf("K=%lld e=%d: NOT collapsed, %lld distinct finals:",K,e,n); for(int i=0;i<n&&i<10;i++) printf(" %lld",y[i]); printf("\n");
}
