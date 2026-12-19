#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static int s(ll x){return __builtin_popcountll(x);}
// G(x)=max_{u<=x} F(u): compute via table up to LIM
#define LIM (1<<22)
static ll Gt[LIM];
int main(){
  ll mx=0; for(ll u=0;u<LIM;u++){ll f=u+s(u); if(f>mx)mx=f; Gt[u]=mx;}
  int Hs[]={128,128,1025,2050,1028}; int bs[]={1,2,1,1,2}; ll claim[]={512,4096,1844,8192,65536};
  for(int c=0;c<5;c++){ ll H=Hs[c]; int b=bs[c]; ll R=H;
    for(int n=0;n<=26;n++){ ll Y=H; for(ll i=(1LL<<n)-1;i>=0;i--){ if(Y>=LIM){printf("overflow\n");return 1;} ll z=Gt[Y]+b-s(i); Y= z>H?z:H; if(Y>R)R=Y; } }
    printf("H=%lld b=%d: max over depth<=26 = %lld (claim %lld)\n",H,b,R,claim[c]);
  }
}
