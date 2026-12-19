#include <stdio.h>
typedef long long ll;
static int s(ll x){return __builtin_popcountll(x);}
int main(){
  ll v=69; for(ll i=57;i<994;i++){ if(i==64&&v!=60)printf("v64=%lld\n",v); v+=s(v)+1-s(i);} printf("a=57,v=69 -> v_994=%lld\n",v);
  for(int marg=12;marg<=16;marg++){ int fails=0; ll first=-1;
    for(ll a=57;a<20000;a++){ ll v=a+marg, i=a; for(ll st=0;st<5000;st++){ v+=s(v)+1-s(i); i++; if(v<0){fails++; if(first<0)first=a; break;} if(v>i+100000)break; } }
    printf("margin %d: lower exits within horizon for a in [57,2e5): %d (first a=%lld)\n",marg,fails,first); }
}
