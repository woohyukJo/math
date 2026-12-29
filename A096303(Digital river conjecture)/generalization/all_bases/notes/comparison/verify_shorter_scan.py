"""Phase part of DirectionalGrid, for 65536 <= b < 262144.
With --grid derive the remaining cases, price both orientations, and
check their two word inequalities. Both residual lists are generated.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from functools import cache
from math import gcd
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from verify_frequency_grid import build
from verify_crossing_potential import log_bounds

BASE=2**16
END=2**18
F=10**6
RELATIVE=((10000,18600),(20000,17800),(30000,17300),(40000,16800),
          (50000,16200),(60000,15700),(70000,15200),(80000,14800),
          (90000,14200),(100000,13700))
SHORT=((135,30),(145,40),(155,60),(165,80),(180,100),(230,125),
       (270,150),(325,190),(410,225),(560,260),(750,280),
       (960,300),(1400,320),(2500,340),(4300,350))
UNIFORM=19400

PART=2048
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"rivers"))

# (number of bits, offset, number of copies, rotation in eighths).
STEPS=((9,6,1,0),(10,13,2,4),(10,14,4,0),(10,0,2,2),(10,12,4,0),
       (11,29,2,4),(11,26,1,0),(11,30,4,2),(10,15,3,6),(10,11,2,1))
REFINE=((11,28,4,0),(11,31,2,4),(11,32,1,6),(11,30,2,0),(11,31,4,3),
        (11,29,4,5),(10,14,6,2),(10,14,6,6),(11,29,6,4))
LARGE=10**6


def parse(raw,i):
    summary=None
    static=[]
    remaining={}
    for line in raw.splitlines():
        kind,*parts=line.split()
        v=tuple(map(int,parts))
        if kind==b'Summary':
            assert summary is None and v[0]==i
            summary=v[1:]
            continue
        m,b,a,l=v[:4]
        assert (b-1)%m==0 and BASE<=b<min(BASE+m,END)
        assert m//PART==i and 0<a<m and l>10 and m%2
        if kind==b'S':
            assert len(v)==5 and b>=230*l
            static.append((m,a,l))
        else:
            assert kind==b'R' and len(v)==8 and b<230*l and v[:4] not in remaining
            p,u,q,w=v[4:]
            remaining[v[:4]]=[p if u<=4000 else LARGE,q if w<=4000 else LARGE,
                              LARGE,LARGE,LARGE]
    assert summary is not None
    small,n,cycles,reps,volume,solved,extra=summary
    assert small+n==PART//2-int(i in (0,127))
    assert n<=reps<=cycles<=2*reps and reps<=volume
    assert len(static)+len(remaining)==extra==reps-solved
    return summary,static,remaining


def query(exe,rows,bits,pad):
    data="".join("%d %d %d %d\n"%x for x in rows).encode("ascii")
    out=subprocess.check_output([exe,str(bits),str(pad)],input=data)
    return (tuple(map(int,line.split())) for line in out.splitlines())


def good(x,y,d=None):
    if max(x,y)>25000:
        return False
    if d is None:
        return x+y<=2*UNIFORM
    return any(d<=md and x+y<=2*cost for md,cost in RELATIVE)


def refine(exe,active,steps):
    counts=[]
    for bits,pad,copies,j in steps:
        if active:
            work=[(m,b,a*pow(2,l*j//8,m)%m,l*min(copies,b//l)) for m,b,a,l in active]
            later={}
            for (key,row),values in zip(active.items(),query(exe,work,bits,pad),strict=True):
                d,p,u,r,q,w,t=values
                assert min(values)>=0
                if pad:
                    row[4]=min(row[4],d)
                idx=2 if pad else 0
                if max(u,r)<=4000:
                    row[idx]=min(row[idx],p)
                if max(w,t)<=4000:
                    row[idx+1]=min(row[idx+1],q)
                if not (good(*row[:2]) or good(*row[2:])):
                    later[key]=row
            active=later
        counts.append(len(active))
    return counts,active


def component(exe,i):
    summary,static,active=parse(subprocess.check_output([exe,str(i)]),i)
    n0=len(active)
    steps,active=refine(exe,active,STEPS)
    for (m,b,a,l),row in active.items():
        if row[4]>100000:
            static.append((m,a,l))
    active={k:v for k,v in active.items() if v[4]<=100000}
    n1=len(active)
    steps2,active=refine(exe,active,REFINE)
    return summary,static,list(active),[n0,*steps,n1,*steps2]


def next_bases(exe,active):
    # A failed test at the least radix can still pass one multiple later.
    needed=[]
    while active:
        needed.extend(active)
        rows={(m,b+m,a,l):[LARGE]*5 for m,b,a,l in active if b+m<END}
        cnt,rows=refine(exe,rows,((9,0,1,0),)+STEPS)
        active=list(rows)
        print("Subsequent radices, still requiring words",len(active),flush=True)
    return needed


@cache
def log_ceiling(x):
    return log_bounds(Q(x))[1]


def price(b,l,plus,minus,fee):
    # The width and logarithmic conditions of CompactEntrance.
    from verify_compact_entrance import ROWS
    C=1-minus
    U=plus-minus+min(49,l)+2
    assert plus<=b//6 and -b//6<=minus<plus
    assert Q(b,2)+9+plus<=Q(".68")*b
    assert 2-plus+b-2>=(b+1)//2+8 and C<=(b+2)//3
    gain=Q(b*(495000-fee),F)-C
    margin=max(gain*lam-log_ceiling(1-(-1//lam))
               for q,_,sigma,_ in ROWS
               for lam in (min(Q(1,q),Q(sigma,1000*U)),) if b*lam>=15)
    assert margin>0,(b,l,plus,minus,fee)
    return margin


def coefficients(m,b,a,l,fee):
    """Price both orientations from their common quadratic moment."""
    x=a
    total=0
    for _ in range(l):
        total+=min(x,m-x)
        x=2*x % m
    assert x==a and 0<a<m and gcd(a,m)==1
    moment=2*F*total//(3*m*l)
    center=3*moment//5-68000
    width=49000-9*fee//100
    half=(width-20000)//2
    plus=(center+half)*b//F
    minus=plus-width*b//F
    budget=(half-7000)*b//F
    lag=b//50
    assert 0<=budget<=b//16 and 3<=lag and lag+1+budget<=b//8
    assert budget+1<=plus<=b//6 and minus+lag+1+budget<=b//6
    assert -(b//6)<=minus<plus
    return plus,minus,budget,lag


def words(exe,needed,word_exe,jobs):
    from verify_strip_word import samples
    required={}
    slack=100
    for (m,b,a,l),z in zip(needed,query(exe,needed,9,0),strict=True):
        _,fp,up,rp,fn,un,rn=z
        assert rp==rn==0 and max(up,un)<=4100
        fee=max(fp,fn)
        assert fee<=110000 and b<=131072
        params=coefficients(m,b,a,l,fee)
        slack=min(slack,price(b,l,params[0],params[1],fee))
        signs=(a,) if l%2==0 and pow(2,l//2,m)==m-1 else (a,m-a)
        for y in signs:
            key=b,m,y,l
            assert key not in required
            required[key]=params
    assert len(required)==1044 and slack>0
    print("Derived words and minimum slack in millionths",
          len(required),slack*F//1,flush=True)
    pending=[]
    for key,(p,n,k,lag) in required.items():
        b,m,a,l=key
        count=samples(b,l,k)
        pending.append((count*b*b,(*key,p,n,k,lag),count))
    pending.sort(reverse=True)

    def run(item):
        _,case,number=item
        line=" ".join(map(str,case))+"\n"
        out=tuple(map(int,subprocess.check_output([word_exe],input=line.encode("ascii")).split()))
        assert len(out)==8 and out[:3]==case[:3],(case,out)
        assert out[3:7]==(number,number,0,0),(case,out)
        return number,out[-1]

    count=lookups=0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for j,(value,cost) in enumerate(pool.map(run,pending),1):
            count+=value
            lookups+=cost
            if j%100==0 or j==len(pending):
                print("Two-sided word tests",j,"of",len(pending),flush=True)
    print("Samples per side, map lookups",count,lookups,flush=True)


def finish(exe,data,word_exe,jobs):
    summary=tuple(map(sum,zip(*(v[0]for v in data),strict=True)))
    stages=tuple(map(sum,zip(*(v[3]for v in data),strict=True)))
    cases=[x for v in data for x in v[1]]
    active=[x for v in data for x in v[2]]
    print("Primary totals",summary,"refinements",stages,flush=True)
    assert len(data)==128 and summary==(20,131050,6292953,3435637,8772267744,3169088,266549)
    assert stages==(266465,51688,7616,4565,2470,1895,1423,1391,1069,1034,998,
                   986,959,850,792,776,740,729,729,728,727)
    assert len(cases)==len(set(cases))==96
    from verify_light_launch import verify_profiles
    verify_profiles(sorted(cases))
    assert len(active)==727 and len(set(active))==727
    needed=next_bases(exe,active)
    assert len(needed)==743 and max(t[1]for t in needed)==115294
    words(exe,needed,word_exe,jobs)

def scalar():
    assert END==128*PART and BASE==2**16
    assert all(8<=bits<=11 and 0<=p<2**bits and h>=1 and 0<=j<8
               for bits,p,h,j in STEPS+REFINE)
    assert END//11<24000 and END*2**40<2**63
    assert Q(19*2048*BASE,5*BASE-19*2048)<12000
    assert 12*END**3<2**63 and 4*F*END**2<2**63
    assert 2*END*2048<2**31
    x=Q(".0041")
    e=x+Q(36,BASE)
    assert x/(BASE-1)+e/(1-e)<Q(".005")
    print("List sizes and numerical ranges passed.",flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid",action="store_true")
    parser.add_argument("--jobs",type=int,default=min(15,os.cpu_count() or 1))
    args=parser.parse_args()
    if args.jobs<1:
        parser.error("Choose at least one worker.")
    scalar()
    if not args.grid:
        return
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/("shorter.exe" if os.name=="nt" else "shorter")
        build(exe,"shorter_scan.c")
        word_exe=Path(tmp)/("moment.exe" if os.name=="nt" else "moment")
        build(word_exe,"../rivers/phase_moment.c")
        data=[]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            tasks=[pool.submit(component,exe,i)for i in range(128)]
            for j,w in enumerate(as_completed(tasks),1):
                data.append(w.result())
                if j%8==0:
                    print(j,"of 128 parts complete",flush=True)
        finish(exe,data,word_exe,args.jobs)


if __name__=="__main__":
    main()
