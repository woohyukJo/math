#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static int s(ll x){return __builtin_popcountll(x);}
int V; // variant
static ll step(ll y, ll t, ll K, int e){
  ll tt = (V&1)? t : t-1;          // time digit argument
  if(y>=0) return y+s(y)-s(tt);
  return y+K-s(-1-y)-s(tt+e);
}
int main(){
  ll K=1024;
  for(V=0;V<2;V++) for(ll t0=32767;t0<=32769;t0++){
    ll lo=-4*K, hi=8*K; ll n=hi-lo+1; ll *y=malloc(n*sizeof(ll));
    for(ll i=0;i<n;i++) y[i]=lo+i;
    ll col=-1, cv=0;
    for(ll t=t0;t>=22755;t--){
      for(ll i=0;i<n;i++) y[i]=step(y[i],t,K,0);
    }
    // distinct count
    ll mn=y[0],mx=y[0]; for(ll i=0;i<n;i++){if(y[i]<mn)mn=y[i]; if(y[i]>mx)mx=y[i];}
    printf("variant %d t0=%lld after t=22755: min %lld max %lld\n",V,t0,mn,mx);
    free(y);
  }
}
