/* A four-digit upper comparison for one class of phases.
 * Read b, least phase, period, class modulo gcd(period,b^4), coefficient.
 * Each skipped interval uses a separately certified two-digit return. */
#ifdef NO_HEADERS
int printf(const char *,...);
int scanf(const char *,...);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef long long I;
enum { MAX=257 };
static int b,D,B,Q,l,H,V,d[MAX];
static I M,ncells;
static unsigned short sums[MAX*MAX*MAX];
static int mod(I v){int a=(int)(v%D);return a<0?a+D:a;}
static int gcd_cell(int u,int v){return v?gcd_cell(v,u%v):u;}
#define check(c) do{if(!(c)){printf("invalid at %d in base %d\n",__LINE__,b);exit(9);}}while(0)

/* On one B-cell, v is the low residue and p the coefficient of Q.
 * A crossing of Q can increase the upper envelope by exactly D. */
static I cell(I x,int a){
    int p=(int)(x/Q),v=(int)(x%Q);
    ++ncells;
    for(int i=0;i<B;i++){
        if(v<0&&p>0){v+=Q;--p;}
        if(v>=Q){
            ++p;v-=Q;
            if(p>=b)return M;
        }
        if(!p&&v<H)v=H-mod(H-v);
        check(p>=0&&0<=v&&v<Q);
        int z=v+sums[v]+p;
        if(p&&v<D)z+=D;
        v=z+a-sums[i];
    }
    return (I)p*Q+v;
}

static int small(int a){
    for(int i=0;i<l;i++){
        int x=V-mod(V+a-1-d[i]);
        if(cell(x,a)>H)return 0;
    }
    return 1;
}

static int follow(int i,int a,int ref){
    I x=V-mod(V+a-1-d[i]);
    for(int j=0;j<b;j++){
        for(int k=0;k<b;k++){
            if(x<=V&&a-j-k<=ref){
                /* The final B-cell was checked at a-2D independently. */
                if(a-j<=ref)return j;
                I t=(I)(j+1)*Q;
                int phase=(int)((i+t)%l);
                x=V-mod(V-t+a-1-d[phase]);
                break;
            }
            x=cell(x,a-j-k);
            check(x<M);
        }
    }
    check(x<=H);
    return b;
}

int main(void){
    int first,ell,group,a,previous=0;
    for(;;){
        int n=scanf("%d%d%d%d%d",&b,&first,&ell,&group,&a);
        if(n<0)break;
        check(n==5&&128<=b&&b<MAX&&1<=first&&first<b-1);
        D=b-1;B=b*b;Q=b*B;M=(I)b*Q;
        H=6*D;V=7*D;
        check(first%(D&-D)==0&&-b/4<=a&&a<=0);
        int x=first;
        l=0;
        do{
            check(first<=x&&x<D&&l<D);
            d[l++]=x;x=2*x%D;
        }while(x!=first);
        int G=gcd_cell(l,(int)(M%l));
        check(l==ell&&0<=group&&group<G);
        if(previous!=b){
            for(int i=1;i<Q;i++)sums[i]=sums[i/b]+i%b;
            previous=b;
        }
        ncells=0;
        int ref=a-1;
        while(ref>-2*D&&!small(ref))--ref;
        check(small(ref)&&small(a-2*D));
        int peak=0;
        for(int i=group;i<l;i+=G){
            int height=follow(i,a,ref);
            if(height>peak)peak=height;
        }
        printf("%d %d %d %d %d %d %d %lld\n",b,first,ell,group,a,ref,peak,ncells);
    }
    return 0;
}
