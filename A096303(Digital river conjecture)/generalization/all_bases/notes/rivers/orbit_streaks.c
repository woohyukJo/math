/* Consecutive necessary tests from CircularReturns, equation (1).
 * For at most 49 indices the circular theorem applies. Otherwise
 * test the unrepeated strings of length 49 on their actual orbits. */
#include "../comparison/phase_orbits.h"

enum {BOUND=1<<18, N=49, PARTS=32};
static U seen[BOUND],lo[BOUND],hi[BOUND],word[BOUND];

/* Keep the factors of the period supported on primes of b. */
static U supported(U l,U b){
    U u=l;
    for(U h;(h=gcdx(u,b))>1;)u/=h;
    return l/u;
}

int main(int argc,char **argv){
    ck(sizeof(U)==4&&sizeof(V)==8&&argc==2);
    U part=atoi(argv[1]);ck(part<PARTS);
    start(BOUND);
    V moduli=0,periods=0,volume=0,eligible=0;
    U peak=0,radix=0,start_at=0;
    for(U b=128+part;b<BOUND;b+=PARTS){
        U D=b-1,k=D&-D,m=D/k;
        if(m==1)continue;
        U full=init(m).ell;
        if(supported(full,b)<=N)continue;
        moduli++;
        for(U s=k;s<D;s+=k){
            if(seen[s]==b)continue;
            U y=s,l=0;
            do{
                ck(y>0&&y<D&&seen[y]!=b&&l<BOUND);
                seen[y]=b;word[l++]=y;
                y=2*y%D;
            }while(y!=s);
            ck(full%l==0);
            volume+=l;
            U g=supported(l,b);
            if(g<=N)continue;
            periods++;
            eligible+=g;
            for(U j=0;j<g;j++){lo[j]=6;hi[j]=(D+3)/2;}
            U L=0;
            for(U j=0,t=0;j<l;j++){
                U v=word[j];
                if(2*v<D&&L<v)L=v;
                if(2*v<=D+3){if(lo[t]<v)lo[t]=v;}
                else if(hi[t]>2*v-D+1)hi[t]=2*v-D+1;
                if(++t==g)t=0;
            }
            for(U j=0;j<g;j++){
                U e=0,h=j,u=6;
                while(e<N){
                    if(lo[h]>u)u=lo[h];
                    if(u>hi[h]||u>L+2)break;
                    if(u>6)u--;
                    e++;h++;if(h==g)h=0;
                }
                if(e>=N){
                    printf("failed %u %u %u %u\n",b,s,g,j);
                    return 1;
                }
                if(e>peak){peak=e;radix=b;start_at=word[j];}
            }
        }
    }
    printf("%u %llu %llu %llu %llu %u %u %u\n",part,moduli,periods,
            volume,eligible,peak,radix,start_at);
    return 0;
}
