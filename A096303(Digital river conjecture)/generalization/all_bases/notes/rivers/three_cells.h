/* Reuse a translated interior cell in each signed lower word.
 * Included after the signed step and reverse comparison in orbit_words.c. */
#ifndef THREE_CELLS_H
#define THREE_CELLS_H

static I middle[CAP];
static int step_count,transfer,proof_cells;
static int minA[4],selected,tag;
static I floor_at(int p,I bound,int a){
    return bound-euclid(bound+a-1-phases[p]);
}

/* The last Q clocks at the target. Keep the largest lift of the cost
 * supported by the overshoot and the remaining one-step test. */
static int end_cell(int p,int a){
    I t=B-Q;
    if(t+middle[p]<D||t+middle[p]>=B)return 0;
    Result z=segment(t+middle[p],t,Q,FINISH,a,0);
    step_count++;
    if(!z.ok||z.x<B)return 0;
    int lift=(int)minimum(D-1,z.x-B);
    if(hit_clock<B){
        int u=(int)(B-1-hit_clock);
        ck(0<=u&&u<Q);
        int after=2*lift+1+a+s[u];
        if(after>lift)lift=after;
    }
    if(lift<transfer)transfer=lift;
    return 1;
}

static int lower_word(int a){
    int g=gcd1(len,Q);
    for(int i=group%g;i<len;i+=g){
        entry[i]=floor_at(i,-H0,a);
        middle[i]=floor_at(i,allow,a);
    }
    /* Only a complete sweep with no changes certifies the inequalities. */
    for(int it=0;it<3;it++){
        int p=group,changed=0,start=step_count;
        do{
            int j=(p+Q)%len;
            if(p%G==group){
                if(entry[p]<=M-B)return 0;
                ck(entry[p]<=-H0&&!euclid(entry[p]+a-1-phases[p]));
                Result z=segment(entry[p],0,Q,LOW,a,0);
                step_count++;
                if(!z.ok)return 0;
                if(middle[j]>z.x-Q){middle[j]=z.x-Q;changed=1;}
            }
            if(middle[p]<-Q)return 0;
            ck(middle[p]<=allow&&!euclid(middle[p]+a-1-phases[p]));
            negative=0;
            Result z=segment(Q+middle[p],Q,Q,LOW,a,0);
            step_count++;
            if(!z.ok||negative)return 0;
            if(middle[j]>z.x-2*Q){middle[j]=z.x-2*Q;changed=1;}
            if(j%G==group){
                z=segment(M-Q+middle[p],M-Q,Q,LOW,a,0);
                step_count++;
                if(!z.ok)return 0;
                if(entry[j]>z.x-M){entry[j]=z.x-M;changed=1;}
            }
            p=j;
        }while(p!=group);
        if(!changed){
            transfer=D-1;
            for(int u=group;u<len;u+=G){
                int v=(u-Q)%len;
                if(v<0)v+=len;
                if(!end_cell(v,a))return 0;
            }
            proof_cells=step_count-start;
            ck(proof_cells==len/g+3*(len/G));
            return 1;
        }
    }
    return 0;
}

/* This bisection is just a proposal. A final test is made on every
 * phase, including the entire period of the unshifted lower bound. */
static int first_trial(int p){
    int lo=-b/4-1,hi=3;
    H0=4*D+b/3;delay=b;allow=3*L;
    while(hi>lo+1){
        int a=lo+(hi-lo)/2;
        Result z=segment(floor_at(p,-H0,a),0,Q,LOW,a,0);
        step_count++;
        if(z.ok&&2*z.x>Q)hi=a;else lo=a;
    }
    return hi;
}

static int attempt_word(int a,int h,int e,int j){
    if(a<minA[e])return 0;
    H0=h*D+b/3;allow=e*L;delay=j*b;
    ck(delay<Q&&H0+allow<Q&&a>=-b/4&&a<=2);
    if(!lower_word(a))return 0;
    if(!recovery(a,h,b<22))return -1;
    selected=a;tag=100*h+10*e+j;
    return 1;
}

static int options(int a){
    if(b<22)return attempt_word(a,4,1,1)==1;
    int order[]={b<64?1:2,b<64?2:1,3},retry[4]={0};
    for(int i=0;i<3;i++){
        int e=order[i],v=attempt_word(a,4,e,1);
        if(v==1)return 1;
        retry[e]=v<0;
    }
    for(int e=1;e<=3;e++)if(retry[e]){
        if(attempt_word(a,4,e,2)==1)return 1;
        for(int h=6;h<=16;h+=2){
            int z=attempt_word(a,h,e,1);
            if(z==1)return 1;
            if(!z)break;
        }
    }
    return 0;
}

static int generate_words(void){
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
        printf("%d %d %d %d %d %d %d %d %d %d\n",
               b,x,n,i,first,selected,tag,transfer,proof_cells,step_count);
    }
    return 0;
}
#endif
