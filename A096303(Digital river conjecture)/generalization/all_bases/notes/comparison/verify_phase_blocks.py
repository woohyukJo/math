"""BlockGrid, including full-orbit arithmetic for 2**22 <= b < 2**23.
Use --grid for both C scans, --means for only the shorter static scan
and --audit for comparisons with direct enumeration on test inputs.
Use --counts to count the analytic savings without testing the remaining
paths. Add --all-orbits to --grid to reproduce the original scan.
"""
import argparse
from concurrent.futures import as_completed, ThreadPoolExecutor
from fractions import Fraction as Q
from functools import cache
from math import factorial, gcd, isqrt
import os
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from verify_frequency_grid import build, PI
from verify_reward_shift import average, loss
from verify_poisson_bound import check as check_poisson

B = 2**22
K = 1024
R = 2**20
SCALE = 2**16
FEE, FIXED, FAST = 15200, 3000, 19900
EDGES = (56, 80, 160, 240, 320, 400, 600, 900, 1200)
CAPS = (43, 65, 83, 108, 130, 180, 245, 327)
PARTS = (
    (1436555, 15625117, 9054251, 4861814343036, 1358),
    (619498, 4277815, 2565613, 1088868311635, 315),
    (125190, 678109, 412725, 117054218214, 102),
)
PUP = Q("3.14160")
ERR = Q(".0000051")
GRID = 512
DEG = 32


def up(x, y=1):
    return -(-x//y)


@cache
def trig(i):
    # Sine and cosine of 2*pi*i/GRID, with absolute error ERR.
    quadrant, j = divmod(i%GRID, GRID//4)
    x = Q(2*j, GRID)*PI
    assert x**24/factorial(24)+Q(1,10**10)+(PUP-PI)/2 < ERR
    u = sum((-1)**r*x**(2*r+1)/factorial(2*r+1) for r in range(12))
    v = sum((-1)**r*x**(2*r)/factorial(2*r) for r in range(12))
    u, v = [Q(t*10**10//1, 10**10) for t in (u,v)]
    return ((u,v),(v,-u),(-u,-v),(-v,u))[quadrant]


def coefficient(k):
    # Real and imaginary parts of twice the coefficient in WeightedBand.
    assert GRID%(2*DEG)==0 and 0<k<DEG
    s,c = trig(k*GRID//(2*DEG))
    assert s>ERR
    a = (1-Q(k, DEG))/DEG
    v = [a*(c+x)/(s+y) for x in (-ERR,ERR) for y in (-ERR,ERR)]
    left, right = min(v)+1/(PUP*DEG), max(v)+1/(PI*DEG)
    sq = a*a+max(left**2,right**2)
    norm = Q(isqrt(sq*10**20//1)+1, 10**10)
    assert norm**2>sq
    return -a,(left+right)/2,(right-left)/2,norm


@cache
def weights():
    caps = {1: Q(".422"), 3: Q(".134"), 5: Q(".086")}
    result = []
    for j in range(1, DEG, 2):
        terms = [(k//j,*coefficient(k)) for k in range(1, DEG) if k//(k & -k)==j]
        bound = sum(c[-1] for c in terms)
        real = caps.get(j,bound)
        if j in caps:
            correction = sum((abs(x)+abs(y))*ERR+eps for h,x,y,eps,n in terms)
            second = sum((2*PUP*h)**2*n for h,x,y,eps,n in terms)
            def value(i):
                return sum(x*trig(h*i)[1]-y*trig(h*i)[0] for h,x,y,eps,n in terms)
            maximum = max(abs(value(i)) for i in range(GRID))
            assert maximum+correction+second/(8*GRID**2) < real <= bound
        result.append((up(bound*SCALE/2),up(real*SCALE/2)))
    assert 2*sum(x for x,y in result)<2*SCALE
    return tuple(result)


def scalar():
    check_poisson()
    assert B==2**22 and PUP>PI
    assert 53*10**6<20*B and Q(FIXED,10**6)+Q(21,B)<Q(".004")
    assert 2*B < 2**24 and 24*24*60 < B-1
    assert 2**23*2**15*2**25<=2**63
    assert 2**25>=2*2**23 and 2**25==32*R
    assert 2*(2*B)**2*K < 2**58 and 2*(2*B)*K*R < 2**55
    assert 31*(2*SCALE)**2*(2*B)<2**63
    # Each block in the fast estimate has length at most 16384.
    # The fixed charge X/b is at most .0199/2.02.
    d = Q(FAST,10**6)
    mass = d/Q("2.02")
    assert mass < Q(".01") and 2*B < 2**26
    e = mass+Q(36,B)
    assert Q(B,B-1)+1/(1-e)<Q("2.02")
    assert d+Q(36,B)/(1-e)+average(Q(16384,B-1)) < Q(".02")
    # Whole-period fast estimate when P>=30, mean error <=.0011.
    assert loss(B,Q(1,120),Q(".0011")+average(Q(B,30*(B-1))))<Q(".02")
    weights()
    print("Coefficient, motion and fast-line bounds passed.",flush=True)

def means(exe, jobs):
    data = "".join(f"{a} {b}\n" for a,b in weights()).encode("ascii")

    def part(i):
        raw = subprocess.check_output([exe,str(i)],input=data)
        result = []
        for line in raw.splitlines():
            lo,hi,n,d,m = map(int,line.split())
            result.append((lo,hi,n,d,m))
            assert n>0 and B//3<=m<2*B
        assert [(a,b) for a,b,*_ in result]==list(zip(EDGES,EDGES[1:]))
        return result

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(part,range(32)))
    all_n = 0
    for i,cap in enumerate(CAPS):
        peak,m = max((r[i][3],r[i][4]) for r in results)
        n = sum(r[i][2] for r in results)
        print("mean",EDGES[i],EDGES[i+1],"pairs",n,"bound",peak,"at modulus",m,flush=True)
        assert peak<cap*1000
        all_n+=n
    assert all_n==1004499
    print("Full-mean tests passed on",all_n,"radix-denominator pairs.", flush=True)


def second(exe, cases):
    data = "".join(f"{b} {m} {a} {l} 1640\n" for b,m,a,l,*_ in cases)
    out = subprocess.check_output([exe],input=data.encode("ascii"))
    return [tuple(map(int,s.split())) for s in out.splitlines()]


def read_primary(raw,i):
    lines = raw.splitlines()
    lo,hi = B+i*(B//128),B+(i+1)*(B//128)
    rows,cases = [],[]
    for s in lines:
        if s.startswith(b"next "):
            case = tuple(map(int,s.split()[1:]))
            b,m,a,l,fee,end,fast = case
            assert lo<=b<hi and b==m*(len(rows)+1)+1 and 4*B*m>b*b
            assert m%2 and gcd(a,m)==1 and 1<=a<m and l*56>b and pow(2,l,m)==1
            assert fee>FEE or end>FIXED or fast>FAST
            cases.append(case)
        else:
            f,n,t,r,vol,count,fee,end,fast,*saved = map(int,s.split())
            if not saved:
                saved = [0]*6
            skipped, cycles, reps, phases, matched, by_shift = saved
            assert 0<=matched<=skipped and 0<=by_shift<=phases
            assert 0<=skipped<=reps<=cycles<=2*reps and phases>=reps
            r+=reps
            vol+=phases
            assert f==len(rows)+1 and 0<=r<=t<=2*r and n<=r and count<=r
            assert n<=(hi-lo+2*f-1)//(2*f) and vol>=r
            assert count==sum(1 for b,m,*_ in cases if m*f+1==b)
            rows.append((n,t,r,vol,count,*saved))
    assert len(rows)==3
    return rows,cases


def finish(results, paths, mode=0):
    cases = []
    total=[0]*6
    for i,expected in enumerate(PARTS):
        row = tuple(sum(rows[i][j] for rows,_ in results) for j in range(5))
        print("cofactor",i+1,"pairs, cycles, representatives, phases, refinements",row,flush=True)
        assert row[:4]==expected[:4] and row[4]<=expected[4]
        saved = [sum(rows[i][j] for rows,_ in results) for j in range(5,11)]
        if mode:
            print("  by bounds, then shift subset", *saved, flush=True)
        total=[x+y for x,y in zip(total,saved)]
        if not mode:
            assert row==expected
    if mode:
        assert total[0]==1941654 and total[3]==5480898634766
        assert total[4:]==[762730,1741806506058]
        print("Handled by frequency bounds", *total[:4], flush=True)
        print("Of these by signed shifts (pairs and visits)", *total[4:], flush=True)
        print("Remaining input to phase scan",
              *[sum(line[j] for line in PARTS)-total[j] for j in range(4)], flush=True)
    if mode==2:
        assert not any(cases for _,cases in results)
        print("Counts only. The remaining comparison paths were not checked.")
        return
    for _,lines in results:
        cases.extend(lines)
    assert len(cases)<=1775 and len(set(t[:3] for t in cases))==len(cases)
    hi_fee = hi_fixed = hi_d = extra = 0
    for case,(fee,fixed,mean) in zip(cases,second(paths,cases),strict=True):
        b,m,a,l,_,_,fast = case
        assert 0<=fee<=FEE and 0<=fixed<=FIXED
        hi_fee=max(hi_fee,fee)
        hi_fixed=max(hi_fixed,fixed)
        if fast>FAST:
            assert b>=30*l and mean<=1100
            hi_d=max(hi_d,mean)
            extra+=1
    print("Refined fee and fixed error",hi_fee,hi_fixed,"full fast tests",extra,hi_d)
    if not mode:
        assert (hi_fee,hi_fixed,extra,hi_d)==(11126,562,24,1090)
    print("All remaining comparisons passed. Refinements",len(cases),flush=True)


def scan(exe, paths, jobs, mode=0):
    def part(i):
        return read_primary(subprocess.check_output([exe,str(i),str(mode)]),i)
    results = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        work = [pool.submit(part,i) for i in range(128)]
        for i,w in enumerate(as_completed(work),1):
            results.append(w.result())
            if i%8==0:
                print(i,"of 128 parts finished",flush=True)
    finish(results,paths,mode)

def reference(b,m,a,l):
    # Split by integer division, then optimize each sign separately.
    # All phases are generated by direct modular doubling.
    t = max(1,(l+820)//1640)
    blocks = [l//t+(i<l%t) for i in range(t)]
    n=max(blocks)
    step=up(K*457*n,100*b)
    unit=2*K*m
    x=a
    heights=[]
    for size in blocks:
        seq=[]
        for _ in range(size):
            seq.append(x)
            x=2*x%m
        heights.append(sorted(seq))
    assert x==a
    from bisect import bisect_left
    peak=span=full=rate=0
    for neg in (False,True):
        v=[0]*K
        acc=[0]*K
        prefix=[]
        h=0
        for z in heights:
            s=len(z)
            mean=(2*sum(z)-m*s)*K
            d=[]
            for j in range(K):
                cutoff=up((j if neg else j+1)*m,K)
                count=bisect_left(z,cutoff)
                y=mean+unit*count-2*m*s*(j+int(neg))
                d.append(-y if neg else y)
            peak=max(peak,max(d))
            acc=[x+y for x,y in zip(acc,d)]
            p=v[-step:]+v+v[:step]
            v=[val+max(p[i:i+2*step+1]) for i,val in enumerate(d)]
            h+=s
            prefix.append((h,min(v),max(v)))
        assert h==l
        full=max(full,max(acc))
        r=up(max(v),l)
        rate=max(rate,r)
        values=[0]+[x-r*h for h,lo,hi in prefix for x in (lo,hi)]
        span=max(span,max(values)-min(values))
    move=up(457*n*R,200*b)
    end=up(span+peak,unit)+n//2+1+up(n*move,R)
    fixed=up(end*R,b)
    return (up((up(rate*R,unit)+move+fixed)*10**6,R),
            up(fixed*10**6,R),up(up(full,l)*10**6,unit))


def audit(exe, paths):
    assert int(subprocess.check_output([exe]))==1640
    cases = [(4197726,4197725,53,83640),(4199203,2099601,19,95634),
             (4464770,4464769,1,92972),(4649706,4649705,93,84540)]
    tests=cases+[(b,m,m-a,l) for b,m,a,l in cases]
    values=second(paths,tests)
    assert values[:len(cases)]==values[len(cases):]
    for entry,line in zip(tests,values,strict=True):
        assert reference(*entry)==line
    # Cumulative potential bound on arbitrary circular intervals.
    rng=Random(303)
    for n in range(1,14):
        for _ in range(12):
            mat=[[rng.randrange(-10,15) for _ in range(5)] for j in range(n)]
            def advance(v,row):
                return [row[j]+max(v[j-1],v[j],v[(j+1)%5]) for j in range(5)]
            v=[[0]*5]
            for row in mat:
                v.append(advance(v[-1],row))
            values=[x*n-i*max(v[n]) for i,col in enumerate(v) for x in col]
            bound=max(values)-min(values)
            for start in range(n):
                a=[0]*5
                for t in range(1,2*n+2):
                    a=advance(a,mat[(start+t-1)%n])
                    assert max(a)*n-t*max(v[n])<=bound
    print("Sorted blocks, reflected paths and circular intervals passed.",flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit",action="store_true")
    parser.add_argument("--means",action="store_true")
    parser.add_argument("--grid",action="store_true")
    parser.add_argument("--counts",action="store_true")
    parser.add_argument("--all-orbits",action="store_true")
    parser.add_argument("--jobs",type=int,default=min(os.cpu_count() or 1,12))
    args=parser.parse_args()
    if args.jobs<1:
        parser.error("Choose at least one worker.")
    if args.all_orbits and not args.grid:
        parser.error("--all-orbits requires --grid")
    if args.counts and args.grid:
        parser.error("--grid already includes counts")
    scalar()
    if not (args.audit or args.means or args.grid or args.counts):
        return
    with TemporaryDirectory() as temp:
        def compiler(name):
            file=Path(temp)/(name+(".exe" if os.name=="nt" else ""))
            build(file,name+".c")
            return file
        if args.audit or args.grid or args.counts:
            exe=compiler("phase_blocks")
        if args.audit or args.grid:
            paths=compiler("phase_paths")
            audit(exe,paths)
        if args.means or args.grid:
            means(compiler("phase_means"),args.jobs)
        if args.counts:
            scan(exe,None,args.jobs,2)
        if args.grid:
            scan(exe,paths,args.jobs,0 if args.all_orbits else 1)


if __name__=="__main__":
    main()
