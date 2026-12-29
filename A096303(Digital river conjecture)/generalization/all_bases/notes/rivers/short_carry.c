/* Finite word tests of ShortCarry. All divisions on signed heights
 * use the Euclidean residue. In this range b^5 fits a signed int. */
#ifdef NO_HEADERS
int printf(const char *, ...);int scanf(const char *, ...);void exit(int);
void *realloc(void *,unsigned long long);void free(void *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
enum { LIMIT=32 };
static int b,D,P,M,B,E,ell,d[LIMIT],clip,entry[LIMIT];
static unsigned char digit[LIMIT*LIMIT*LIMIT];
static int *ceiling,room,used,hulls,exact;
#define ck(z) do{if(!(z)){printf("invalid %d\n",__LINE__);exit(9);}}while(0)
static int low(int x,int y){return x<y?x:y;}
static int high(int x,int y){return x>y?x:y;}
static int mod(int x){int t=x%D;return t<0?t+D:t;}
static int ds(int x){
    ck(x>=0&&x/P<P);
    return digit[x/P]+digit[x%P];
}
static int signed_ds(int x){
    ck(-B<=x&&x<M);
    return x<0?ds(x+B)-b:ds(x);
}
static int upper(int x){
    int r=x%P;
    int y=x+ds(x);
    if(x>=P&&r<8*D){
        int v=x-r+r%D-D;
        y=high(y,v+ds(v));
    }
    return y;
}
static int lower(int x){
    int r=(x<0?x+B:x)%P;
    int y=x+signed_ds(x);
    if(r>P-8*D){
        int v=x-r+P+mod(r-P);
        if(v<M)y=low(y,v+signed_ds(v));
    }
    return y;
}

/* Check the upper envelope. */
static void ceiling_word(int a,int p){
    int H=6*D+high(a,0),V=H+(a>0?2:1)*D;
    int x=V-mod(V+a-1-d[p]);
    ck(V<b*b&&a<=D-3);
    if(a>0)ck(8+a<=D);
    for(int t=0;t<M;t++){
        if(x<H)x=H-mod(H-t+a-1-d[p]);
        ck(0<=x&&x<B-D);
        x=upper(x)+a-ds(t);
        if(++p==ell)p=0;
    }
    ck(x<=H);
}
static int extend(int A,int x,int p){
    ck(x<=-clip&&x>=M-B);
    for(int t=0;t<M;t++){
        int h=low(M-clip,t+E);
        if(t<=b)h=0;
        if(x>h)x=h-mod(h-t+A-1-d[p]);
        ck(-B<x&&x<M);
        x=lower(x)+A-ds(t);
        if(++p==ell)p=0;
    }
    return low(x-M,-clip-mod(-clip+A-1-d[p]));
}
static int gcd(int a,int v){return v?gcd(v,a%v):a;}
static void barrier(int A){
    int g=gcd(M,ell);
    for(int i=0;i<g;i++){
        int x=-clip-mod(-clip+A-1-d[i]);
        for(int round=0;;round++){
            ck(round<12);
            int p=i,start=x;
            do{
                entry[p]=x;
                x=extend(A,x,p);
                p=(p+M)%ell;
            }while(p!=i);
            if(x>=start)break;
        }
    }
    for(int p=0;p<ell;p++){
        int q=(p+M)%ell;
        ck(mod(entry[p]+A-1-d[p])==0);
        ck(extend(A,entry[p],p)>=entry[q]);
        int v=M-1-entry[p];
        for(int u=M-1;u>=0&&v>=0;u--){
            ck(v<B-D);
            v=upper(v)-A-ds(u);
        }
        ck(v<0);
    }
}
/* The phase-free maximum of F through x. */
static int all(int x){
    ck(x>=0&&x<P*P&&x<10000000);
    if(x>=room){
        while(x>=room)room=room?2*room:512;
        ceiling=realloc(ceiling,(unsigned long long)room*sizeof(int));
        ck(ceiling!=0);
    }
    while(used<=x){
        int y=used+ds(used);
        ceiling[used]=used?high(y,ceiling[used-1]):y;
        used++;
    }
    return ceiling[x];
}
static void single(int K,int A){
    exact++;
    for(int i=0;i<ell;i++){
        int p=i,v=-1;
        for(int u=K+E-1;u>=0;u--){
            int h=K-2-2*mod(d[p]-u-A);
            if(v>=0){
                ck(mod(v-u-A+1+d[p])==0);
                h=high(h,upper(v));
            }
            v=h-A-ds(u);
            if(++p==ell)p=0;
        }
        for(int j=0;j<b&&v>=0;j++)v=upper(v)+1-K-A+ds(j);
        ck(v<0);
    }
}
static void interval(int i,int j,int A){
    hulls++;
    int K=D*j,v=-1;
    for(int u=K+E-1;u>=0;u--)
        v=high(all(high(v,0)),K-2)-A-ds(u);
    for(int t=0;t<b&&v>=0;t++)v=all(v)+1-D*i-A+ds(t);
    if(v<0)return;
    if(i==j){single(K,A);return;}
    int m=(i+j)/2;
    interval(i,m,A);
    interval(m+1,j,A);
}
static void run(int x,int A){
    ck(11<=b&&b<LIMIT&&-1<=A&&A<=2);
    D=b-1;E=b*b;P=E*b;M=P*b;B=M*b;
    clip=4*D+b/3;
    ck(0<x&&x<D&&x%(D&-D)==0);
    int y=x;ell=0;
    do{
        ck(y>=x&&ell<D);
        d[ell++]=y;
        y=2*y%D;
    }while(y!=x);
    for(int i=1;i<P;i++)digit[i]=digit[i/b]+i%b;
    for(int i=0;i<ell;i++)ceiling_word(A-1,i);
    barrier(A);
    used=exact=hulls=0;
    for(int k=5;k*D<M;k*=2)interval(k,low(2*k-1,(M-1)/D),A);
    printf("%d %d %d %d %d %d %d\n",b,x,ell,A,hulls,exact,used);
}
int main(void){
    int x,A;
    for(;;){
        int n=scanf("%d%d%d",&b,&x,&A);
        if(n<0)break;
        ck(n==3);
        run(x,A);
    }
    free(ceiling);
    return 0;
}
