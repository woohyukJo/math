/* Directed phase cases left by the analytic grid. The pricing rule is
 * in verify_shorter_scan.py. Only the word operations of row_tests.h
 * are used here. Its smaller-radix pricing arrays are not indexed. */
#include "row_tests.h"

int main(void){
    ok(sizeof(int)==4&&sizeof(I)==8&&sizeof(V)==8);
    for(;;){
        int base,m,a,ell,plus,minus,k,lag;
        int ct=scanf("%d%d%d%d%d%d%d%d",&base,&m,&a,&ell,&plus,&minus,&k,&lag);
        if(ct<0)break;
        ok(ct==8&&base>=65536&&base<=MX&&3<=m&&m<base&&(base-1)%m==0);
        ok(0<a&&a<m&&gcdx(a,m)==1&&ell>10&&ell<base-1);
        ok(0<=k&&k<=base/16&&lag>=3&&lag+1+k<=base/8);
        ok(minus+lag+1+k<=base/6&&minus>=-base/6);
        ok(k+1<=plus&&plus<=base/6&&plus>minus);
        prepare(base,((base-1)/m)*a,ell,12);
        for(int i=1;i<ell;i++)ok(ph[i]!=ph[0]);
        barriers();
        failure=failq=0;
        int upper=run_set(1,plus,k,lag,12);
        int lower=upper>0?run_set(0,minus,k,lag,12):0;
        printf("%d %d %d %d %d %d %d %llu\n",
               b,m,a,upper,lower,failure,failq,evals);
        clear_all();
    }
    return 0;
}
