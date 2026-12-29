/* Clipped block potentials in either direction. C11 on a 64-bit host.
 * Dijkstra proposes the heights. The certificate is the full set of
 * local inequalities checked in the final scan. See BlockPotentials. */
#ifdef NO_HEADERS
int printf(const char *, ...);
int scanf(const char *, ...);
void *malloc(unsigned long long);
void free(void *);
void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef long long Z;
enum { BASE_LIMIT=128, RANGE=4096, OFFSET=2048, UNIT=100000000 };
static int b,D,L,K,W,P,word,reverse,ph[BASE_LIMIT],*heap,*pos,N;
static int cut,jump,testing,slot_phase;
static unsigned short *ds;
static Z *dist,limit,sink,power[RANGE];
static unsigned long long edges;

#define ck(z) do{if(!(z)){printf("invalid %d\n",__LINE__);exit(9);}}while(0)
static void offer(int node,Z d){
    if(d>=dist[node])return;
    ck(!testing&&pos[node]>=0);
    int i=pos[node];
    if(i==0)i=++N;
    dist[node]=d;
    while(i>1&&dist[heap[i/2]]>d){
        heap[i]=heap[i/2];
        pos[heap[i]]=i;
        i/=2;
    }
    heap[i]=node;
    pos[node]=i;
}
static int pop(void){
    int x=heap[1],y=heap[N--],i=1;
    while(i*2<=N){
        int j=i*2;
        if(j<N&&dist[heap[j+1]]<dist[heap[j]])j++;
        if(dist[heap[j]]>=dist[y])break;
        heap[i]=heap[j];
        pos[heap[i]]=i;
        i=j;
    }
    heap[i]=y;
    pos[y]=i;
    pos[x]=-1;
    return x;
}

static void targets(int r,int i,int u,Z src){
    if(slot_phase>=0&&(i-u-slot_phase)%L)return;
    /* From any zero in the initial interval also test the suffix
       beginning at every slot of the time word. */
    int phase=reverse?-ph[i]-1:ph[i]+1+u;
    int residue=(phase-r)%D;
    if(residue<0)residue+=D;
    int dstphase=(i+word-u)%L;
    for(int delta=-(K+8)*D+residue;delta<cut+ds[u];delta+=D){
        int x=r;
        Z value=src;
        if(testing)edges++;
        for(int t=u;t<word;t++){
            int j=ds[t]-delta;
            if(j<=-cut){value=limit;break;}
            ck(OFFSET+j<RANGE);
            value+=power[OFFSET+j];
            if(value>=limit)break;
            x+=ds[x]-j;
            if(x<0)break;
            if(x>=P){
                if(value<sink){ck(!testing);sink=value;}
                break;
            }
        }
        if(value<limit&&x>=0&&x<P)offer(x*L+dstphase,value);
    }
}
static void proposal(int count){
    N=testing=0;
    sink=limit;
    for(int i=0;i<count;i++){dist[i]=limit;pos[i]=0;}
    for(int r=0;r<W;r++)for(int i=0;i<L;i++){
        offer(r*L+i,0);
        for(int u=1;u<word;u++)targets(r,i,u,0);
    }
    int tail=W;
    while(N){
        int y=pop(),x=y/L,i=y%L;
        if(dist[y]>=sink)break;
        targets(x,i,0,dist[y]);
        /* All sufficiently long downward moves have free edges. */
        for(;tail<=x-jump;tail++)
            for(int j=0;j<L;j++)offer(tail*L+j,dist[y]);
    }
}
static void check(int count){
    testing=1;edges=0;
    ck(sink>0&&sink<=limit);
    for(int i=0;i<count;i++){
        if(dist[i]>sink)dist[i]=sink;
        ck(dist[i]>=0&&(i>=W*L||dist[i]==0));
    }
    Z high=0;
    for(int r=0;r<P;r++){
        if(r>=jump)for(int i=0;i<L;i++){
            Z z=dist[(r-jump)*L+i];
            if(high<z)high=z;
        }
        for(int i=0;i<L;i++){
            Z z=dist[r*L+i];
            ck(z>=high);
            targets(r,i,0,z);
            if(r<W)for(int u=1;u<word;u++)targets(r,i,u,0);
        }
    }
}
static void run(int start){
    ck(sizeof(Z)==8&&sizeof(int)==4&&11<=b&&b<BASE_LIMIT);
    D=b-1;
    ck(reverse==0||reverse==1);
    ck(start>0&&start<D&&start%(D&-D)==0);
    ck(2<=K&&K<=5);
    L=0;int x=start;
    do{ck(L<D&&x>=start);ph[L++]=x;x=2*x%D;}while(x!=start);
    if(slot_phase>=0)ck(!reverse&&slot_phase<L&&b%L==0);
    P=1;
    for(int i=0;i<K;i++){ck(P<=8000000/b);P*=b;}
    ck(0<W&&W<P&&limit>=UNIT&&limit<=1000000000000000ll);
    ck((Z)P*L<=200000000);
    int count=P*L;
    word=reverse?1:b;
    jump=8*D*word;
    power[OFFSET]=UNIT;
    for(int i=OFFSET+1;i<RANGE;i++)power[i]=power[i-1]*D/b;
    cut=0;
    while(power[OFFSET-cut]<limit){
        ++cut;ck(cut<OFFSET);
        power[OFFSET-cut]=power[OFFSET-cut+1]*b/D;
    }
    ck((K+9)*D+OFFSET<RANGE);
    ds=malloc(P*sizeof(unsigned short));
    dist=malloc((Z)count*sizeof(Z));
    heap=malloc((Z)(count+1)*sizeof(int));
    pos=malloc((Z)count*sizeof(int));
    ck(ds&&dist&&heap&&pos);
    ds[0]=0;
    for(int y=1;y<P;y++)ds[y]=ds[y/b]+y%b;
    proposal(count);
    check(count);
    printf("%d %d %d %d %d %lld %llu\n",b,start,L,slot_phase<0?reverse:2+slot_phase,K,sink,edges);
    free(ds);free(dist);free(heap);free(pos);
}
int main(void){
    for(;;){
        int start;
        int got=scanf("%d%d%d%d%d%lld",&b,&start,&reverse,&K,&W,&limit);
        if(got<0)break;
        ck(got==6);
        /* Codes 2+i select the phase at slot zero in a forward row. */
        slot_phase=reverse>=2?reverse-2:-1;
        if(slot_phase>=0)reverse=0;
        run(start);
    }
    return 0;
}
