/* Default mode requires every floor in SuffixEntrance.
 * With "try", a failed four-digit bound is reported with peak -1.
 * Read b, least phase, period, class modulo gcd(period,b^4), coefficient. */
#include "floor_cells.h"

int main(int argc,char **argv){
    int first,ell,group,a;
    int trial=argc==2&&argv[1][0]=='t';
    check(argc==1||trial);
    for(;;){
        int n=scanf("%d%d%d%d%d",&b,&first,&ell,&group,&a);
        if(n<0)break;
        check(n==5);
        int G=init_group(first,ell,group);
        check(-b/4-1<=a&&a<=1);
        if(!trial)check(b>=128&&a>=-b/4&&a<=0);
        H=6*D+(a>0?a:0);
        V=H+(a>0?2:1)*D;
        check(V<B&&a+8<=D);
        int ref=a-1;
        while(ref>-2*D&&!small(ref))--ref;
        check(small(ref)&&small(a-2*D));
        int peak=0;
        for(int i=group;i<l;i+=G){
            int height=follow(i,a,ref,0);
            if(height<0){check(trial);peak=-1;break;}
            if(height>peak)peak=height;
        }
        printf("%d %d %d %d %d %d %d %lld\n",b,first,ell,group,a,ref,peak,ncells);
    }
    return 0;
}
