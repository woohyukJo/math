/* Propose signed endpoint data, retaining the phase and cut values. */
#define main orbit_words_entry_point
#include "orbit_words.c"
#undef main

int main(void){
    int x,base,n,i;
    for(;;){
        int c=scanf("%d%d%d%d%d%d%d",&base,&x,&n,&i,&minA[1],&minA[2],&minA[3]);
        if(c<0)break;
        ck(c==7);
        setup(base,x,n);
        ck(0<=i&&i<G);
        group=i;step_count=proof_cells=tag=transfer=0;
        selected=3;
        int first=b<22?-1:first_trial(i);
        for(int a=first;a<=2;a++)if(options(a))break;
        if(!tag)proof_cells=transfer=0;
        printf("%d %d %d %d %d %d %d %d %d %d",b,x,n,i,first,selected,tag,transfer,proof_cells,step_count);
        if(tag){
            for(int p=i;p<len;p+=G)printf(" %lld",entry[p]);
            int g=gcd1(len,Q);
            for(int p=i%g;p<len;p+=g)printf(" %lld",middle[p]);
        }
        printf("\n");
    }
    return 0;
}
