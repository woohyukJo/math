#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef long long ll;
static int s(ll x){return __builtin_popcountll(x);}
static uint64_t rs=88172645463325252ULL; static uint64_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){
  int m=atoi(argv[1]); int trials=atoi(argv[2]); ll B=1LL<<m; double worst=0; int stayed=0;
  for(int tr=0;tr<trials;tr++){
    ll v = rnd()%(B/2+16); ll i=B/2; int ok=1;
    while(i<B){ v=v+s(v)+1-s(i); i++; if(v<0||v>=B){ok=0;break;} }
    if(ok){stayed++; double r=(double)v/B; if(r>worst)worst=r;}
  }
  printf("m=%d stayed=%d/%d worst vB/B=%.4f\n",m,stayed,trials,worst);
}
