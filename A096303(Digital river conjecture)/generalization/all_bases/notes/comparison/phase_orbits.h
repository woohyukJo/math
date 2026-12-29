/* Common modular orbit calculations for the phase estimates. */
#ifndef PHASE_ORBITS_H
#define PHASE_ORBITS_H
#ifdef NO_HEADERS
int printf(const char*,...);
int scanf(const char*,...);
int atoi(const char*);
void exit(int);
void qsort(void*,unsigned long long,unsigned long long,int(*)(const void*,const void*));
void *calloc(unsigned long long, unsigned long long);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef unsigned int U;
typedef unsigned long long V;
typedef long long S;
typedef struct{U m,phi,ell,c,r[12],L[12];} Mod;
static U *sieve;
static U gcdx(U a,U b){while(b){U t=a%b;a=b;b=t;}return a;}
static U power(U a,U b,U m){
 U y=1;
 while(b){if(b&1)y=(V)a*y%m;a=(V)a*a%m;b>>=1;}
 return y;
}
static void start(U n){
 sieve=calloc(n+1,sizeof(U));if(!sieve)exit(9);
 for(U i=2;i<=n;i++)if(!sieve[i]){
   for(U j=i;j<=n;j+=i)if(!sieve[j])sieve[j]=i;
 }
}
static U order2(U m,U phi){
 U h=phi;
 for(U x=phi;x>1;){
   U p=sieve[x];
   do{x/=p;}while(x%p==0);
   while(h%p==0&&power(2,h/p,m)==1)h/=p;
 }
 return h;
}
static Mod init(U m){
 Mod out={m,1,1,0};
 while(m>1){
   U i=out.c++,p=sieve[m],q=1;if(i>=12)exit(9);
   do{q*=p;m/=p;}while(m%p==0);
   out.L[i]=q;
   U phi=q-q/p;
   out.phi*=phi;
   out.r[i]=order2(q,phi);
   out.ell=out.ell/gcdx(out.ell,out.r[i])*out.r[i];
 }
 return out;
}
/* Reduce the orbit identifier to small local quotients. The mixed
 * radix code is injective on their tuples. */
static U orbit_code(const Mod *M,U a) {
 U s=1,R[12],b[12];
 for(U i=0;i<M->c;i++){
   U o=1;
   for(U j=0;j<M->c;j++)if(i!=j)o=o/gcdx(o,M->r[j])*M->r[j];
   U d=gcdx(o,M->r[i]);
   s=s/gcdx(s,d)*d;
   U j=M->r[i]/d;
   b[i]=power(2,j,M->L[i]);
   R[i]=power(a,j,M->L[i]);
 }
 if(s>M->phi/M->ell)exit(4);
 U code=M->m;
 for(U j=0;j<s;j++){
   U c=0;
   for(U i=0;i<M->c;i++){
      c=c*M->L[i]+R[i];
      R[i]=(V)R[i]*b[i]%M->L[i];
   }
   if(c<code)code=c;
 }
 return code;
}

static void ck(int z){if(!z)exit(9);}
static V up(V a,V b){return a/b+(a%b!=0);}
static S high(S x,S y){return x>y?x:y;}
static S low(S x,S y){return x<y?x:y;}

#endif
