/* Scalar bounds and integer phase sums for MovingRows. */
#ifndef MOTION_ROWS_H
#define MOTION_ROWS_H

/* Interpolate the two values of n, keeping a common q. */
static int goodgap(int gain,int width,int nu,int total){
 if(gain<=0||width<=0)return 0;
 int n0=max_count(gain,b/15);
 if(n0<160||width>available(n0,n0))return 0;
 int n1=max_count(gain+nu*total,b/15);
 return width+total<=available(n0,n1);
}

/* All lengths are counted in units 1/b. One search per rounded
 * first-level gain suffices for the whole dyadic interval. */
static int rad2[20],rad3[20];
static void launch_lengths(int B0){
 for(int v=0;v<=17;v++){
   int t=0,k[20],time[20];
   int best=1000000;
   for(int s=1;s<=B0;s*=2){
      int h=0;
      I y=1024LL*s,unit=1024LL*B0;
      while(y<(I)1024*(2*B0+s)){
          y+=hi64(v*y/10,y*unit/(2*unit+y));
          h++;ok(h<128);
      }
      k[t]=s;time[t++]=h;
      best=mn(best,s+h);
   }
   rad2[v]=best+3;
   int x=best+1,m=0,j=0;
   while(m<2*B0){
      int d=0;
      for(int i=0;i<t;i++){
         int z=mn(B0,x+m-k[i])-1;
         if(z>0)d=mx(d,z/time[i]);
      }
      ok(d>=1);
      m+=d;
      j++;ok(j<1024);
   }
   rad3[v]=x+j+3;
   ok(100*best<B0&&100*j<B0);
 }
}

typedef struct {int d,p,L,w,v,lambda;} Shape;
static Shape form(int lambda,int p){
 int ones=0;
 for(int i=0;i<l;i++)ones+=2*sorted[i]>D;
 ok(0<ones&&ones<l&&ones<=18*(l-ones));
 I r=(I)D*l,t=0;
 for(int i=0;i<l;i++){
    r=lo64(r,(I)(i+ones)*D-(I)l*sorted[i]);
    if(i>=ones)continue;
    I a=i?D-sorted[l-i]:0,z=D-sorted[l-i-1];
    I actual=lo64(z*SCALE,(I)D*SCALE/2)-hi64(a*SCALE,(I)D*p);
    if(actual>0)t+=actual*((I)l*SCALE/(l-ones+i)-SCALE);
 }
 int dv=mx(SCALE/2-lambda,SCALE/2-(int)(r*SCALE/((I)l*D)));
 ok(0<=dv&&dv<=SCALE/2);
 int w=mn(181000,ceil_div(t,(I)D*SCALE)+160);
 int L=mn(62500,w-p+8);
 int p0=mn(166667,p+8);
 int v=mn(17,10*(SCALE-2*dv)/(SCALE/2+p0+dv));
 Shape e={dv,p0,L,w,v,lambda};return e;
}
static const Shape affine={0,82000,42000,124000,17,500000};
static int thresholds(Shape a,Prices u,int fplus,int fminus){
 if(fplus>25000||fminus>25000)return 0;
 int plus=ceil_div((I)fplus*b,SCALE);
 int minus=ceil_div((I)fminus*b,SCALE);
 int r2=rad2[a.v],r3=rad3[a.v];
 int x=ceil_div((I)a.L*b,SCALE);
 int p=ceil_div((I)a.p*b,SCALE);
 if(p+plus+43+u.top+1>68*b/100||p+plus+43>b/5)return 0;
 if((I)a.lambda*b<=(I)(x+r2+2*r3+34)*SCALE)return 0;
 if(x+r2+2*r3+34>109*b/1000)return 0;
 int g=u.g-x-r2-2*r3-minus-90;
 int w=r3+plus+minus+134+u.span;
 int nu=a.w<=140000?11:8;
 return goodgap(g,w,nu,ceil_div((I)a.w*b,(nu+1)*SCALE));
}
static int simple(Shape a,Prices u){
 if(100*l>b)return 0;
 int H=3500500+a.p+a.d;
 int s=1+ceil_div((I)H*l,2*b);
 int U=ceil_div((I)l*SCALE,4*b)+ceil_div((I)H*l*l,4*B);
 return thresholds(a,u,s+U,s+U);
}

/* Moving bins for u=-z. For a full list, time runs from 0 to n/b.
 * The ray parameter is u+t with Lipschitz constant H. */
enum { FINE=16384 };
static int bins[FINE],floorx[FINE],dval[MX];
static inline int freq(int x){return floorx[x&(FINE-1)]+l*(int)floorq(x,FINE);}

static Pair tilted(int bits,int pad,int H,int copies){
 const int K=1<<bits,G=FINE/K,c0=10;
 int rsz=l*copies,nn=(10*b)/(H*K);
 ok(K<=ANGMAX&&nn>0&&rsz<=b);
 int t=(rsz+nn-1)/nn,n=rsz/t,r=rsz%t,L=n+(r!=0);
 Pair z={0};
 int ones=0;
 for(int i=0;i<l;i++){
    int v=(int)((I)ph[i]*FINE/D);dval[i]=v;
    if(pad)bins[v]++;
    ones+=2*ph[i]>D;
 }
 if(pad){
    int a=0;
    for(int i=0;i<FINE;i++){floorx[i]=a;a+=bins[i];bins[i]=0;}
    ok(a==l);
 }
 for(int h=0;h<K;h++)left[h]=right[h]=col[0][0][h+1]=col[0][1][h+1]=0;
 int f=0,start=0;
 I peak[2]={0},dim=pad?l:FINE;
 ok(t<=PATHMAX);
 for(int j=0;j<t;j++){
    int g=n+(j<r);
    int off0=(int)((I)start*FINE*c0/(b*10)),off1=ceil_div((I)(start+g)*FINE*c0,b*10);
    int a=0,an=0;
    for(int i=0;i<g;i++){
       int x=ph[f],v=dval[f];
       int p=v+off0,q=v+off1;
       left[(p&(FINE-1))/G]++;right[(q&(FINE-1))/G]++;
       a+=(2*x>D)-p/FINE;
       an+=(2*x>D)-q/FINE;
       if(++f==l)f=0;
    }
    start+=g;
    S *pp=col[j&1][0]+1,*nn0=col[j&1][1]+1;
    S *po=col[(j+1)&1][0]+1,*no=col[(j+1)&1][1]+1;
    pp[-1]=pp[K-1];pp[K]=pp[0];nn0[-1]=nn0[K-1];nn0[K]=nn0[0];
    I mx0=-(1ll<<60),mx1=mx0,mn0=-mx0,mn1=mn0,up0=0,up1=0;
    for(int k=0;k<K;k++){
       I v,w;
       if(pad){
         v=(I)a*l-(I)g*(ones+freq((k+pad)*G-off0));
         w=-(I)an*l+(I)g*(ones+freq((k-pad)*G-off1));
       }else{
         v=(I)a*FINE-(I)g*(k*G-off0+FINE/2);
         w=-(I)an*FINE+(I)g*(k*G-off1+FINE/2);
       }
       a+=left[k];an+=right[k];left[k]=right[k]=0;
       up0=hi64(up0,v);up1=hi64(up1,w);
       po[k]=neighbor(pp+k-1)+v;
       no[k]=neighbor(nn0+k-1)+w;
       mx0=hi64(mx0,po[k]);mx1=hi64(mx1,no[k]);
       mn0=lo64(mn0,po[k]);mn1=lo64(mn1,no[k]);
    }
    peak[0]=hi64(peak[0],up0);peak[1]=hi64(peak[1],up1);
    hi[j][0]=mx0;hi[j][1]=mx1;lo[j][0]=mn0;lo[j][1]=mn1;
 }
 for(int i=0;i<2;i++){
    I end=hi[t-1][i],top=0,bottom=0;
    for(int j=0;j<t;j++){
       I h=end*((j+1)*n+mn(j+1,r));
       top=hi64(top,hi[j][i]*rsz-h);
       bottom=lo64(bottom,lo[j][i]*rsz-h);
    }
    I mult=dim*rsz;
    I E=(top-bottom+mult-1)/mult+2,fee,fixed,rate=0;
    if(!pad){
      int v=ceil_div((I)L*(H+c0)*SCALE,20*b)+ceil_div(SCALE,FINE);
      int d=ceil_div(peak[i]+L*G,FINE)+1;
      fixed=ceil_div((E+d+(L+1)/2)*SCALE+(I)L*v,b);
      fee=ceil_div(hi64(0,end+(I)rsz*G)*SCALE,mult)+fixed+v;
    }else{
      int sep=ceil_div((I)(pad+2)*SCALE,K)+ceil_div((I)c0*L*SCALE,b*10)+ceil_div(SCALE,FINE);
      rate=ceil_div(hi64(end,0)*SCALE,mult);
      int d=ceil_div(peak[i],l)+1;
      fixed=ceil_div((E+d+L)*SCALE+(I)L*sep,b);
      fee=sep+fixed+2*rate;
    }
    ok(fee>=0&&fee<100*SCALE);
    z.side[i]=(Direction){(U)fee,(U)fixed,(U)rate};
 }
 return z;
}

static int motion(Prices u,int lambda){
 static int prev;
 int B0=16384;
 while(2*B0<=b)B0*=2;
 if(prev!=B0){launch_lengths(B0);prev=B0;}
 Shape p=form(lambda,u.p);
 if(simple(p,u))return 1;

 /* One affine and two empirical partitions. Keep the best certified
  * charge on each side of a single field. */
 int xp=1000000,ym=1000000;
 for(int j=0;j<3;j++){
    Shape a=j?p:affine;
    int H=ceil_div(2500500+mx(110000,a.p)+a.d,100000);
    Pair z=tilted(j==2?10:9,6*j,H,j==2?mn(2,b/l):1);
    Direction x=z.side[0],y=z.side[1];
    if((I)x.fixed+7*(I)x.rate<=55000)xp=mn(xp,x.fee);
    if((I)y.fixed+7*(I)y.rate<=55000)ym=mn(ym,y.fee);
    if(thresholds(a,u,xp,ym))return j?3:2;
    if(!j)xp=ym=1000000;
 }
 return 0;
}
#endif
