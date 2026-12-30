/* SinglePhaseLoss. A success certifies the initial order for the
 * propagation argument. Failure is inconclusive. */
#include "floor_cells.h"

/* Exact continuation through a cell of B clocks, with reuse under
 * translations by B whenever both high-digit changes agree. */
enum { ECAP=1<<16, MCAP=1<<20 };
static int states[ECAP],temp[ECAP];
typedef struct{
  int id,v,c,q;
  int low,high,end;
} Transfer;
static Transfer pool[MCAP],edges[MCAP];
static int high(int q){return q<Q?sums[q]:1+sums[q-Q];}
static int epoch,actual,maxstates,maxsurv;
static I queried;
static int sgnfloor(I y){return (int)(y/B-(y%B<0));}
static int agree(int p,Transfer *r){
   int low=sgnfloor(r->low),hi=sgnfloor(r->high);
   if(p==r->q)return 1;
   if(p% b+low>=0&&p%b+hi<b&&r->q%b+low>=0&&r->q%b+hi<b)return 1;
   for(int i=low;i<=hi;i++)
      if(high(p+i)-high(p)!=high(r->q+i)-high(r->q))return 0;
   return 1;
}
static int until_floor(I x,int a,int j0,int length,I top){
  if(x<=H)return 1;
  if(x>=top)return 0;
  for(int j=j0*b;j<length*b;j++){
     int p=(int)(x/B),v=(int)(x%B);
     I base=(I)p*B;
     int c=a+high(p)-sums[j];
     unsigned k=((unsigned)v*2654435769u+(unsigned)c*1717179u)&(MCAP-1);
     Transfer *r=&pool[k];
     unsigned e=(k+((unsigned)(p%b))*1450789u)&(MCAP-1);
     if(!(r->id==epoch&&r->v==v&&r->c==c&&base+r->low>H&&base+r->high<top&&agree(p,r)))r=&edges[e];
     queried++;
     if(r->id==epoch&&r->v==v&&r->c==c&&base+r->low>H&&base+r->high<top&&agree(p,r)){
         x=base+r->end;continue;
     }
     ++actual;
     if(actual>330000)return 0;
     I low=x,peak=x;
     int q=p;
     for(int i=0;i<B;i++){
        v+=high(q)+sums[v]+a-sums[j]-sums[i];
        if(v>=B){v-=B;++q;}
        else if(v<0){v+=B;--q;}
        I w=(I)q*B+v;
        if(w<=H)return 1;
        if(w>=top)return 0;
        if(w<low)low=w;
        if(w>peak)peak=w;
     }
     int init=(int)(x-base);
     x=(I)q*B+v;
     if(p%b+sgnfloor(low-base)>=0&&p%b+sgnfloor(peak-base)<b)r=&pool[k];
     *r=(Transfer){epoch,init,c,p,(int)(low-base),(int)(peak-base),(int)(x-base)};
  }
  return 0;
}

/* Translate by qQ. On [-Q,2Q) the whole update depends on
 * the two orders of the neighboring carries and on the relative height. */
enum { KEYS=1<<14 };
typedef struct {int id,v,left,right,end;} Shift;
static Shift packet[KEYS];
static int shifts,lastq;
static int degree(int x){int n=0;while(x%b==0){x/=b;n++;}return n;}
static int drift_tail(int x,int a,int ph,int ref){
    int y=x-Q;
    for(int q=1;q<=8*Q;q++){
        int h=degree(q),k=degree(q+1);
        unsigned key=((unsigned)y*21823u+(unsigned)h*729u+(unsigned)k*37u)&(KEYS-1);
        Shift *z=&packet[key];
        if(z->id==epoch&&z->v==y&&z->left==h&&z->right==k)y=z->end;
        else{
            if(++shifts>512)return 0;
            int in=y;
            for(int i=0;i<Q;i++){
                if(y< -Q||y>=2*Q)return 0;
                int extra=y<0?(3+h)*D-1-sums[-1-y]:y<Q?sums[y]:1-k*D+sums[y-Q];
                y+=extra+a-sums[i];
            }
            *z=(Shift){epoch,in,h,k,y};
        }
        if(q%Q==0&&y<=H){
            int u=(ph+(I)q*Q)%l;
            if(follow(u,a,ref,1)<0)return 0;
            lastq=q/Q;
            return 1;
        }
        y-=Q;
    }
    return 0;
}
static int early(int ph,int a,int ref){
   int init=ph;
   int size=0;
   int t=0,end=(a-ref)*B;
   check(end<Q);
   for(int j=0;j<a-ref;j++){
     int adj0=a-j;
     for(int u=0;u<B;u++,t++){
       int limit=t?H:V;
       check(size+18<=ECAP);
       for(int x=limit-mod(limit+a-1-t-d[ph]);x>=0;x-=D)states[size++]=x;
       if(++ph==l)ph=0;
       int delta=adj0-sums[u],cnt=0;
       for(int k=0;k<size;k++){
           int x=states[k],z=x+sums[x/Q]+sums[x%Q]+delta;
           if(z<0)continue;
           if(z>=M)return 0;
           int j0=cnt;
           while(j0&&temp[j0-1]<z)--j0;
           if(j0&&temp[j0-1]==z)continue;
           for(int m=cnt;m>j0;--m)temp[m]=temp[m-1];
           temp[j0]=z;cnt++;
       }
       if(cnt>maxstates)maxstates=cnt;
       size=cnt;
       for(int j0=0;j0<size;j0++)states[j0]=temp[j0];
     }
   }
   check(t==end);
   /* Once the later starts are covered, keep only earlier states.
    * On reaching H, the late upper test covers their continuation. */
   int act=0;
   for(int k=0;k<size;k++){
      int x=states[k];
      if(x<=V)break;
      int q=x/Q,v=x%Q;
      for(int i=end;i<Q;i++){
          v+=sums[q]+sums[v]+a-sums[i];
          if(v>=Q){v-=Q;++q;if(q>=b)return 0;}
          else if(v<0){v+=Q;--q;}
          if(q<0||(!q&&v<=H))break;
      }
      if(q<0||(!q&&v<=H))continue;
      int newx=q*Q+v;
      if(newx<=V)continue;
      int i=0;
      while(i<act&&temp[i]!=newx)i++;
      if(i==act)temp[act++]=newx;
   }
   if(act>maxsurv)maxsurv=act;
   for(int k=0;k<act;k++){
      if(until_floor(temp[k],a,1,B,2*M*b))continue;
      if(!drift_tail(temp[k],a,init,ref))return 0;
   }
   return 1;
}
int main(void){
    int first,ell,group,a;
    for(;;){
        int ct=scanf("%d%d%d%d%d",&b,&first,&ell,&group,&a);
        if(ct<0)break;
        check(ct==5&&43<=b&&b<=127&&-b/4<=a&&a<=1);
        int G=init_group(first,ell,group);
        H=16*D;V=H+D;
        check(V<B);
        int ref=a-1;
        while(ref>-2*D&&!small(ref))--ref;
        check(small(ref)&&small(a-2*D)&&small(a-1-2*D));
        queried=actual=maxstates=maxsurv=shifts=lastq=0;
        ++epoch;
        int good=(a-ref<b);
        for(int i=group;good&&i<l;i+=G)good=follow(i,a-1,ref,0)>=0;
        if(good)good=follow(group,a,ref,1)>=0;
        if(good)good=early(group,a,ref);
        printf("%d %d %d %d %d %d %d %lld %lld %d %d %d %d %d\n",
               b,first,l,group,a,good,ref,ncells,queried,actual,
               maxstates,maxsurv,shifts,lastq);
    }
    return 0;
}
