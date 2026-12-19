#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef long long ll;
static int s(ll x){return __builtin_popcountll(x);}
static uint64_t rs=88172645463325252ULL; static uint64_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
// returns 1 if upward exit by time B, 0 if lower exit, 2 if time B reached inside
int run(ll B, ll a, ll v, ll *ti){
  ll i=a;
  while(i<B){ v = v + s(v) + 1 - s(i); i++;
    if(v>=B){*ti=i; return 1;} if(v<0){*ti=i; return 0;} }
  *ti=i; return 2;
}
int main(int argc,char**argv){
  int m=atoi(argv[1]); int trials=atoi(argv[2]); ll B=1LL<<m;
  int bad=0;
  for(int tr=0;tr<trials;tr++){
    ll a, v;
    int mode=tr%4;
    if(mode==0){a=rnd()%B; ll lo=a+16; if(lo>=B) continue; v=lo+rnd()%(B-lo);}
    else if(mode==1){a=rnd()%B; v=a+16; if(v>=B) continue;}
    else if(mode==2){a=rnd()%57; v=a+rnd()%20;}
    else {int k=1+rnd()%(m-1); ll C=((rnd()%(B>>k))|1)<<k; if(C>=B)continue; a=C-1-(rnd()%40); if(a<0)continue; v=a+16+rnd()%3; if(v>=B)continue;}
    ll ti; int r=run(B,a,v,&ti);
    if(r!=1){bad++; if(bad<10) printf("FAIL m=%d a=%lld v=%lld result=%d at i=%lld\n",m,a,v,r,ti);}
  }
  printf("m=%d trials=%d bad=%d\n",m,trials,bad);
}
