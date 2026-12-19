#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static int s(ll x){return __builtin_popcountll(x);}
static ll step(ll y, ll t, ll K, int e){
  if(y>=0) return y+s(y)-s(t-1);
  return y+K-s(-1-y)-s(t-1+e);
}
int main(int argc,char**argv){
  ll K=1024; ll lo=-4*K, hi=8*K; ll t0=32768;
  ll n=hi-lo+1; ll *y=malloc(n*sizeof(ll));
  for(ll i=0;i<n;i++) y[i]=lo+i;
  for(ll t=t0;t>=1;t--){
    ll mn=y[0],mx=y[0];
    for(ll i=0;i<n;i++){y[i]=step(y[i],t,K,0); if(y[i]<mn)mn=y[i]; if(y[i]>mx)mx=y[i];}
    if(mn==mx){printf("collapsed after update t=%lld value=%lld\n",t,mn); 
      // continue to see final
      ll v=mn; for(ll u=t-1;u>=1;u--) v=step(v,u,K,0); printf("final value at t=1: %lld\n",v); return 0;}
  }
  printf("no collapse\n");
}
