"""Range proof for PhaseEnergy and AllPeriods23.
Use --grid to rebuild the orbit tables for all remaining full denominators.
The default checks only the analytic and scalar parts independent of the grid.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from math import factorial
import os
import subprocess
from tempfile import TemporaryDirectory
from fractions import Fraction as Q
from functools import cache
from math import isqrt
from pathlib import Path

from verify_coherent_spectrum import S, HALF, upper, mul, ceil_cost, motions, SLATES, penalties
from verify_block_spectrum import root as root_up, rounded
from verify_crossing_potential import log_bounds
from verify_frequency_grid import PI, build
from verify_reward_shift import constant, average, loss
from verify_weighted_band import polys

B=2**23
WIDTH=2**18
STAT=2**19
TMAX=Q(465,100)
TOP=680
SIGMA=Q(".970")
P1=(3,4,5,6,8,10,12,16,20,24,28,32,36,40)


def parse(txt,task):
    rows=txt.splitlines()
    i,count=map(int,rows[0].split())
    assert i==task
    data=[]
    for line in rows[1:]:
        j,D,L,n,low,high,*coeff=map(int,line.split())
        assert (D,L)==((16,16),(32,32),(64,128))[j//40] and n>0
        assert 0<=j<120 and 3<=j%40<40 and 16<=D<=128 and D%16==0
        assert L>=16 and B+i*WIDTH<=low+1<=high+1<B+(i+1)*WIDTH
        H=(465*D+99)//100
        assert len(coeff)==7+4*H
        values=tuple(zip(*[iter(coeff[7:])]*4,strict=True))
        data.append((task,j,D,L,n,low,high,tuple(coeff[:7]),values))
    assert sum(v[4] for v in data)==count
    return data


@cache
def tails():
    w=polys()
    d0=d1=h0=h1=Q(0)
    for k in range(1,120):
        a=k//(k & -k)
        t=TMAX*k/TOP
        assert 0<t<1
        u=1/(1-t)
        assert TOP-TMAX*k>2*root_up(k)
        d0+=w[k]*k*(u+1)
        d1+=w[k]*k*root_up(a)*(u*u+1)
        h0+=w[k]*log_bounds(u)[1]
        h1+=w[k]*root_up(a)*t*u
    assert Q(".5")+log_bounds(Q(3500,TOP))[1]<Q("2.14")
    return upper(d0/(2*PI*TOP)),upper(d1/(2*PI*TOP**2)),upper(h0/PI),upper(h1/(PI*TOP))


def group(data):
    base=B+min(x[0] for x in data)*WIDTH
    end=B+(1+max(x[0] for x in data))*WIDTH
    p=min(x[1]%40 for x in data)
    high=1+max(x[1]%40 for x in data)
    coef=[Q(max(x[7][i] for x in data),STAT) for i in range(6)]
    index=max(x[7][6] for x in data)
    u=Q(high,isqrt(base))
    delta0=Q(2*high,base)
    d0=1-Q(1,index)
    d1=root_up(d0)
    d=upper(coef[1]*u*d1+delta0*Q("1.8"),10**5)
    ds=upper(coef[0]*u*d1+250*delta0,10**4)
    eps=upper(min(coef[5]*d1,Q("11.70")*d0)*u+250*delta0,10**4)
    reserve=upper(coef[2]*high*d1+Q(2,isqrt(base))/PI*high)
    angle=Q(isqrt(end)+1,3500)/PI
    a,b,h0,h1=tails()
    dt=upper(a+b*high)
    C=Q("2.14")
    jt=upper(h0+h1*high+root_up((C+Q(high,TOP))*(C*coef[3]**2+Q(high,TOP)*coef[4]**2))/PI)
    band=[]
    for i in range(75):
        par=[]
        for x in data:
            step=x[2]//16
            par.extend(x[8][step*i:step*(i+1)])
        R,D,Z,J=[max(t)for t in zip(*par,strict=True)]
        cost=R+ceil_cost(dt*Q(i+1,16)*(1+Q(1,16*p)))
        weights=[cost-x for x in penalties(Q(i,16))]
        band.append((D+ceil_cost(dt),Z+ceil_cost(dt),J+ceil_cost(jt),weights))
    return base,end,p,high,d,ds,eps,reserve,angle,band

N=120
UP=Q("3.14160")
RADIX=(0,1,2,4,8,12,16)
COUNTS=(62486,62619,125081,249295,248529,247947)


def weights():
    # For angle pi*x use the nearer endpoint of [0,pi].
    vals=[]
    unit=10**10
    for i in range(1,N):
        x=Q(i,N)
        z=PI*min(x,1-x)
        s=sum((-1)**k*z**(2*k+1)/factorial(2*k+1) for k in range(12))
        c=sum((-1)**k*z**(2*k)/factorial(2*k) for k in range(12))
        assert z**24/factorial(24)<Q(1,unit)
        err=Q(2,unit)+(UP-PI)/2
        s=Q(s*unit//1,unit)
        c=Q(c*unit//1,unit) * (1 if i<=N//2 else -1)
        assert s>err and s+err>0
        # A=pi*x*(1-x)/sin(pi*x)+x*cos(pi*x)
        lo=PI*x*(1-x)/(s+err)+x*(c-err)
        hi=UP*x*(1-x)/(s-err)+x*(c+err)
        assert lo>0 and s>0
        length=root_up(hi*hi+(x*(s+err))**2)
        vals.append((rounded(hi),rounded(length/(PI*i)),rounded((s+err)/(2*PI*N))))
    upper=[]
    for y,_,_ in reversed(vals):
        upper.append(max(y,upper[-1] if upper else 0))
    assert Q(385,1000)**2>Q(4,27)
    assert max(upper)<Q("1.04") and sum(upper)<Q(".66")*N
    assert sum(y*y for y in upper)<Q(".57")*N
    assert [v[1] for v in vals]==polys()[1:]
    return tuple((-(-w*2**31//1),-(-y*2**19//1),-(-y*2**19/(2*PI*k)//1),-(-z*2**19//1))
                  for k,(y,w,z) in enumerate(vals,1))


def estimate(table,motion,d,eps,base,reserve,angle,p,*,
             D=16,L=16,slates=SLATES,linear=15,spatial=False):
    """Price a cost cell. The default parameters are those of PhaseGrid."""
    a,b,v,e,y,z,q,style = motion
    lo,hi = a-HALF-d,b+Q("1.5")+d
    mixed = lo<=0<=hi
    STRETCH=1+Q(1,L*p)
    l = 0 if mixed else min(abs(lo),abs(hi))
    h = max(-lo,hi)
    i0,i1 = int(D*l/STRETCH),int(D*h)
    assert i1<len(table)
    bands = table[i0:i1+1]
    den = max(t[0] for t in bands)
    fixed = max(t[2] for t in bands)+ceil_cost(Q(".001"))
    jump = den
    if style in (0,3):
        j0 = 0 if mixed else int(D*(l+HALF)/STRETCH)
        j1 = int(D*(h-HALF))
        assert 0<=j0<=j1<len(table)
        jump = min(den,max(t[1] for t in table[j0:j1+1]))
    if style==2:
        assert a>=Q(".92")
        wait = mul(den,ceil_cost(max(0,Q("1.5")+d-a)))
    else:
        wait = 0
    rate0 = ceil_cost(Q(12,isqrt(base))+reserve)
    extra = mul(den,ceil_cost(eps))
    edge = mul(den,ceil_cost(eps/4))
    sq = ceil_cost(eps**2)
    v,e,y,z,q = map(ceil_cost,(v,e,y,z,q))
    upper = 100*S
    who = None
    limit = len(slates) if mixed else linear
    rs = map(max,zip(*(row[3][:limit] for row in bands),strict=True))
    for n,r in enumerate(rs):
        tau,beta,k = slates[n]
        u = int(k*S)+extra+beta*sq
        g = edge+beta*sq
        rate = max(0,r)+rate0+mul(u,v)
        end = fixed+mul(u,e)+g*(2 if mixed else 1)
        seam = jump+(2*g if mixed else 0)
        if style==1:
            rate += mul(max(0,jump-u),y)
            end += 2*jump+mul(max(0,jump-u),z)+max(0,u-jump)
        else:
            rate += mul(jump,y)
            end += mul(jump,z)+jump+wait
            seam += wait
        piece = 2*rate+seam+tau*S
        # SpatialFeedback needs R < .01 and qR < .012. All its q are >=1.48.
        allow = q<1480000
        if spatial and q<2*S:
            r = isqrt(base)
            allow |= 100*(rate+seam)<r*S and 250*q*(rate+seam)<3*r*S*S
        if not tau and allow:
            piece = min(piece,mul(q,rate+seam)+seam)
        value = piece+end
        if value<upper:
            upper,who = value,(tau,beta,int(k*2),style)
    return upper+ceil_cost(angle*(h+Q(1,3))),who



def fast(base,p):
    ans=Q(".0244")
    if p>=4:
        m=1/(104*PI*p)+constant(p)/isqrt(base)
        ans=min(ans,loss(B,m,average(Q(B,p*(B-1)))))
    return ans


def score(info,step=10):
    base,end,p,high,d,ds,eps,reserve,angle,band=info
    tests=[]
    a=-307
    while a<307:
        b=min(307,a+step)
        l,r=Q(a,100),Q(b,100)
        if not(l>Q(".082")+d and r<Q(".92")):
            if r>=Q(".92") and l>Q(".5") and l<Q(".92"):
                l=Q(".92")
            for motion in motions(l,r,d,ds,eps):
                cost,who=estimate(band,motion,d,eps,base,reserve,angle,p)
                tests.append((cost,a,who))
        a=b
    worst=max(tests)
    cap=Q(worst[0],S)
    h=max(1,isqrt(base)//(high-1))
    orig=upper(Q(2*high,base)+(Q(1,h)+Q(high-1,isqrt(base))*(log_bounds(Q(h))[1]+Q(".81")+Q(1,30*h*h)))/PI)
    orig=min(orig,d+Q(1,240)+reserve/isqrt(base))
    fee=fast(base,p)
    r=Q(".000178")
    eta=Q(1,240)+(cap+Q("5.44"))/isqrt(base)+Q(2860,base)
    g=Q(".5163")-orig-d-fee-3*r-eta-Q(120,base)
    w=max(Q(".029"),r+2*eta+Q(1500,base))
    gap=SIGMA*g/w-log_bounds(1+end*w/SIGMA)[1]
    assert d<Q(".015") and ds<Q(".86")
    assert cap<Q("34.132")
    assert cap/isqrt(base)+Q(260,base)<Q(".013")
    assert Q(".055")+eta+Q(20,B)<Q(".18")
    extra=Q(".066")*3/55
    assert Q(250000)*SIGMA<=base*w and SIGMA>=20*(w+extra)
    assert 1+log_bounds(1+end*(w+extra)/SIGMA)[1]<Q(52,3)*SIGMA
    assert gap>Q(".0269"),(base,p,gap)
    return gap,worst,(base,end,p,high,d,ds,eps,reserve,orig,fee,g,w)

def scalar():
    x=weights()
    assert len(x)==N-1 and sum(y[0]for y in x)*10<18*2**31
    assert Q("1.04")*sum(Q(1,k)for k in range(1,N))/PI<Q("1.8")
    assert Q("11.70")**2>=2*Q(".57")*N and Q("2.08")*N<250
    assert Q("4.65")*((isqrt(B+16*WIDTH)+1)/(PI*3500))**2/isqrt(B)<Q(".001")
    assert RADIX[0]==0 and RADIX[-1]==16 and B+16*WIDTH==3*2**22
    assert P1[0]==3 and P1[-1]==40
    assert all(i<j for runs in (P1,RADIX) for i,j in zip(runs,runs[1:]))
    assert Q("34.132")/isqrt(B)+Q(260,B)<Q(".013")
    assert Q("1.8")*3*2**25+238<2**28
    assert (Q("1.8")*3*2**25+238)**2*119<2**62
    assert (238*550000)**2*119<2**62
    assert 1300*128*256*300000**2<2**63
    assert (1300*300000+2)**2<2**63
    assert 2**31*720<2**42 and 2**42*10**6<2**64
    tails()
    print("Space weights, temporal tails and scalar bounds passed.",flush=True)


def finish(rows):
    assert sum(r[4]for r in rows)==995957
    cases=0
    for i,j,needed in zip(RADIX[:-1],RADIX[1:],COUNTS,strict=True):
        data=[x for x in rows if i<=x[0]<j]
        assert sum(x[4]for x in data)==needed
        charges,slacks,errors=[],[],[]
        for p,h in zip(P1,P1[1:]):
            part=[x for x in data if p<=x[1]%40<h]
            assert part
            slack,maximum,params=score(group(part))
            charges.append(maximum[0])
            slacks.append(slack)
            errors.append(params[4])
            cases+=1
        print("shards",i,j,"bases",needed,"charge",max(charges),
              "d",max(errors)*S//1,"margin",min(slacks)*S//1,flush=True)
    assert cases==78
    print("All 995957 bases passed the 78 comparisons.")


def run(exe,jobs):
    encoded="\n".join(" ".join(map(str,row)) for row in weights()).encode("ascii")
    rows=[]
    def calc(i):
        line=subprocess.check_output([exe,str(i)],input=encoded)
        return parse(line.decode("ascii"),i)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        calls=[pool.submit(calc,i)for i in range(16)]
        for i,future in enumerate(as_completed(calls),1):
            rows.extend(future.result())
            print(i,"of 16 shards,",sum(r[4]for r in rows),"bases",flush=True)
    finish(rows)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid",action="store_true")
    parser.add_argument("--audit",action="store_true")
    parser.add_argument("--jobs",type=int,default=min(os.cpu_count() or 1,12))
    args=parser.parse_args()
    if args.jobs<1:
        parser.error("Choose at least one worker.")
    scalar()
    if not (args.audit or args.grid):
        return
    with TemporaryDirectory() as temp:
        exe=Path(temp)/("energy.exe" if os.name=="nt" else "energy")
        build(exe,"phase_energy.c")
        check=subprocess.check_output([exe]).decode("ascii").strip()
        assert check=="checked 1644 moduli and 22502 classes"
        print(check,flush=True)
        if args.grid:
            run(exe,args.jobs)


if __name__=="__main__":
    main()
