/* A continuous bound for the allowed width. See AutomaticWeight. */
#ifndef ENTRY_FRACTION_H
#define ENTRY_FRACTION_H
/* No list of choices of q, j, or the crossing point is needed.
 * All values except q and j are in millionths. */
enum {LAST_Q=16384};
static int use_fraction;
static int log_lo[LAST_Q+1],log_hi[LAST_Q+1],fraction[LAST_Q+1];
static int h_lo[256],h_hi[256];
static int ratio_cap(int E,int mu,int q){
 ok(0<E&&E<2*SCALE);
 return (int)(11LL*E*SCALE/(11*SCALE+mu+ceil_div(52*SCALE,q)-E));
}
/* The adjusted endpoints of the two affine lower bounds are e,f.
 * Their maximum changes slope at x/(x+y). */
static int coefficient(int q){
 int j=q/160;
 while((I)(160*(j+1)-q)*(160*(j+1)-q)<=6400LL*q)j++;
 ok(7<=j&&20*j<=q&&j<256);
 int h=h_lo[j],H=h_hi[j],v=ceil_div(2LL*j*SCALE,q);
 int A=SCALE+log_lo[j]+980000/q-ceil_div((I)j*(4*SCALE+log_hi[q]-log_lo[j]),q);
 int e[2],f[2];
 for(int i=0;i<2;i++){
    int mu=i*SCALE;
    int D0=661500+5*mu/8-ceil_div(2020000,q);
    int U=ceil_div(694000LL*(mu+v),SCALE+h)+ceil_div(4500000,q);
    e[i]=(int)((I)(A+mu)*SCALE/(SCALE+H))-U;
    f[i]=(int)(((I)(A+mu)*SCALE+(I)(h-SCALE)*D0)/(2*H))-U;
 }
 int x=e[0]-f[0],y=f[1]-e[1];
 ok(x>0&&y>0);
 int m=ceil_div((I)x*SCALE,x+y);
 int E=(int)(((I)y*e[0]+(I)x*e[1])/(x+y));
 int s=mn(ratio_cap(e[0],0,q),ratio_cap(f[1],SCALE,q));
 s=mn(s,ratio_cap(E,m,q));
 s=mn(s,(int)(((I)380000-ceil_div(10*SCALE,q))*(SCALE+h)/1388000)-v);
 s=mn(s,SCALE-ceil_div(2*SCALE,q))-1;
 ok(0<s&&s<SCALE&&2*j*SCALE>3*(SCALE+H));
 ok(1388LL*(s+v)<(380000LL-ceil_div(10*SCALE,q))*1000*(SCALE+h)/SCALE);
 return s;
}
static void make_fraction(void){
 use_fraction=1;
 for(int i=1;i<256;i++){
   h_lo[i]=h_lo[i-1]+SCALE/i;
   h_hi[i]=h_hi[i-1]+ceil_div(SCALE,i);
 }
 const I unit=1000000000LL;
 I p=0,r=0;
 /* Lower and upper bounds by midpoint and trapezoid sums. */
 for(int i=1;i<LAST_Q;i++){
    int k=i<32?100:1;
    for(int j=k*i;j<k*i+k;j++){
       p+=2*unit/(2*j+1);
       r+=ceil_div(unit/2,j)+ceil_div(unit/2,j+1);
    }
    log_lo[i+1]=(int)(p/1000);
    log_hi[i+1]=ceil_div(r,1000);
 }
 for(int i=160;i<=LAST_Q;i++)fraction[i]=mx(fraction[i-1],coefficient(i));
}
static int max_count(int gain,int limit){
 int l0=0,h=limit+1;
 while(h-l0>1){
    int k=(l0+h)/2;
    if(cost[k]<=gain)l0=k;else h=k;
 }
 return l0;
}
static int available(int n,int m){
 return (int)((I)fraction[mn(n,LAST_Q)]*m/SCALE);
}
#endif
