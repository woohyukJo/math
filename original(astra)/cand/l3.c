#include <stdio.h>
typedef long long ll;
static int s(ll x){return __builtin_popcountll(x);}
static ll G(ll x){ ll best=x+s(x); for(int b=0;b<62;b++) if(x>>b&1){ ll u=(x&~(1LL<<b))|((1LL<<b)-1); ll f=u+s(u); if(f>best)best=f;} return best;}
int main(){
  int js[]={5,6,7,9,10,11,12,14,15,16,17,18,19,21};
  for(int p=2;p<=15;p++){ ll H=1LL<<p, H3=1LL<<(3*p); int j=js[p-2]; ll Z=H, M=H;
    for(ll i=0;i<(1LL<<j);i++){ ll z=G(Z)-s(i); Z= z>H?z:H; if(Z>M)M=Z; }
    printf("p=%2d j=%2d Z(2^j)=%s max=%lld <=H^3:%s\n",p,j,Z==H?"H":"not H",M,M<=H3?"yes":"NO");
  }
  // carry check (7),(8)
  int minslack=1<<30, bad=0;
  for(ll k=32;k<4096;k++){ ll R=0,M=0; for(ll j=k+15;j>=0;j--){ ll a=R-1; if(a<0)a=0; ll g=G(a); ll m=k-2>g?k-2:g; R=m-s(j); if(R>M)M=R; }
    int bits=64-__builtin_clzll(M); ll sl=2*k-(R+2*bits+4); if(!(M<4*k)||sl<0)bad++; if(sl<minslack)minslack=sl; }
  printf("carry: bad=%d minslack=%d\n",bad,minslack);
}
