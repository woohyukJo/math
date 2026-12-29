"""Ordered phase certificates from 2**18 to 2**22.

Use --grid to run all parts. With --audit only the independent small
comparisons are performed. Plain execution verifies the scalar bounds.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from math import gcd
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_frequency_grid import build

B = 2**18
END = 2**22
PART = 2**14
EDGES = (1,320,400,500,800,1200,1800,2600,6000)
SHORT = ((320,110),(370,125),(400,150),(500,190),(800,245),
         (1200,300),(1800,340),(2600,370))
RELATIVE = ((20000,13500),(40000,13000),(60000,11550),
            (80000,11000),(100000,10300))
EXPECTED = (
    (1880635,53003074,29443113,2012551995251,3080148),
    (32970,7921893,4221292,26431321984,2),
    (28068,8368554,4464161,22547999614,0),
    (49374,20465338,10888843,39269357326,0),
    (31642,20066137,10578630,24874063460,0),
    (24020,22481830,11810553,18680791864,0),
    (16053,21993838,11530725,12556824863,0),
    (21855,52929306,27605173,17495287421,0),
)
# Number of bin bits, comparison offset, repetitions, eighths of a rotation.
STEPS = ((10,9,4,0),(10,8,4,4),(10,7,4,2),(10,10,8,6),(10,9,8,2),
         (11,18,4,2),(11,22,1,0),(11,22,2,4),(11,22,4,2),
         (11,23,2,4),(11,23,1,1),(11,23,2,3))


def scalar():
    assert PART*256==END and B==2**18
    assert sum(row[0] for row in EXPECTED)+12533==END//2-2
    assert sum(row[2] for row in EXPECTED)==110542490
    assert sum(row[3] for row in EXPECTED)==2174407641783
    assert all(k in (10,11) and 0<c<40 and 0<=j<8 and n>=1
               for k,c,n,j in STEPS)
    assert max(EDGES)==6000 and EDGES[0]==1
    assert tuple(p for p,d in SHORT if p!=370)==EDGES[1:-1]
    assert 2**22*2**40<2**63 and 2**22*2**8<=2**30
    assert 2**19*2**9<=2**30 and 3*2**29<2000000000
    assert 4*2**30*END<2**63 and 32*END**2<2**63
    # If T=floor(b/a), the number of pieces is at most ceil(a*b/(b-a)).
    assert Q(18*512*B,5*B-18*512)<2304
    assert Q(19*2048*B,5*B-19*2048)<10000
    assert 11+29==40
    assert all(0<d<=100000 and cost<=13500 for d,cost in RELATIVE)
    print("Coverage and integer range checks passed.",flush=True)


def primary(raw,part):
    records=[]
    summary=[]
    skipped=None
    pending=[0]*8
    for line in raw.splitlines():
        if line.startswith((b"R ",b"S ")):
            kind,*fields=line.split()
            m,b,a,l,value,*more=map(int,fields)
            assert m//PART==part and m%2 and 3<=m<END-1
            assert B<=b<min(END,B+m) and (b-1)%m==0
            assert 0<a<m and 0<l<m
            if kind==b"R":
                assert b<320*l and len(more)==1 and (value>15200 or more[0]>3000)
                pending[0]+=1
                records.append((m,b,a,l))
            else:
                assert 320*l<=b<6000*l and not more
                k=max(i for i,p in enumerate(EDGES) if p*l<=b)
                pending[k]+=1
                assert any(b>=p*l and value<=1000*d for p,d in SHORT)
        elif line.startswith(b"Part "):
            _,i,h=line.split()
            assert skipped is None and int(i)==part
            skipped=int(h)
        else:
            h,edge,*rest=line.split()
            j=len(summary)
            assert h==b"Row" and int(edge)==EDGES[j]
            mods,orbits,seen,phases,extra,peak=map(int,rest)
            assert 0<=mods<=seen<=orbits<=2*seen and seen<=phases
            assert 0<=extra<=seen and pending[j]==extra
            if not j:
                assert peak<=15200
            else:
                assert any(EDGES[j]>=p and peak<=1000*d for p,d in SHORT)
            summary.append((mods,orbits,seen,phases,extra,peak))
    assert len(summary)==8 and skipped is not None
    assert sum(row[0] for row in summary)+skipped==PART//2-(part in (0,255))
    return summary,skipped,records


def batch(paths,records,args=()):
    data="".join("%d %d %d %d\n"%t for t in records).encode("ascii")
    return subprocess.check_output([paths,*map(str,args)],input=data)


def remaining(raw,records):
    rest=[]
    counts=Counter()
    for q,line in zip(records,raw.splitlines(),strict=True):
        d,fee,fixed,rate=map(int,line.split())
        assert min(d,fee,fixed,rate)>=0 and fixed+2*rate<=fee
        if max(fixed,rate)<=3000:
            for limit,bound in RELATIVE:
                if d<=limit and fee<=bound:
                    counts[limit]+=1
                    break
            else:
                rest.append(q)
        else:
            rest.append(q)
    assert sum(counts.values())+len(rest)==len(records)
    return rest,counts


def part_result(first,second,idx):
    rows,skipped,cases=primary(first,idx)
    rest,counts=remaining(second,cases)
    return rows,skipped,rest,counts


def finish(data,paths):
    assert len(data)==256 and sum(x[1] for x in data)==12533
    for i,expected in enumerate(EXPECTED):
        row=tuple(sum(d[0][i][j] for d in data) for j in range(5))
        peak=max(d[0][i][5] for d in data)
        assert row==expected
        print("P >=",EDGES[i],row,"peak",peak,flush=True)
    todo=[t for x in data for t in x[2]]
    counts=sum((x[3] for x in data),Counter())
    print("Remaining for refinements",len(todo),flush=True)
    assert len(todo)==3234
    for bits,pad,reps,j in STEPS:
        rotated=[(m,b,a*pow(2,j*l//8,m)%m,l*min(reps,b//l)) for m,b,a,l in todo]
        raw=batch(paths,rotated,(bits,1,pad))
        todo,more=remaining(raw,todo)
        counts.update(more)
        print("Bins, pad, copies, eighths",2**bits,pad,reps,j,"remaining",len(todo),flush=True)
    assert not todo and sum(counts.values())==EXPECTED[0][-1]
    print("By discrepancy ceiling",sorted(counts.items()),flush=True)


def run(scan,paths,jobs):
    def task(i):
        first=subprocess.check_output([scan,str(i)])
        rows,skipped,cases=primary(first,i)
        rest,counts=remaining(batch(paths,cases),cases)
        return rows,skipped,rest,counts
    result=[]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures=[pool.submit(task,i) for i in range(255,-1,-1)]
        for i,item in enumerate(as_completed(futures),1):
            result.append(item.result())
            if i%16==0:
                print(i,"of 256 parts complete",flush=True)
    finish(result,paths)

def independent(entry,bits,pad=None):
    # Direct rational-grid computation without packed residues or wrapped arrays.
    m,b,a,l=entry
    K=1<<bits
    speed=18 if pad is None else 19
    target=b*5//(speed*K)
    t=-(-l//target)
    lens=[l//t+(j<l%t) for j in range(t)]
    L=max(lens)
    seq=[a]
    for _ in range(l):
        seq.append(2*seq[-1]%m)
    assert seq[-1]==a
    seq.pop()

    def counts(phase):
        h=[0]*K
        for x in phase:
            h[x*K//m]+=1
        u=sum(h[K//2:])
        result=[]
        for v in h:
            result.append(u)
            u+=v
        return result

    acc=counts(seq)
    v=[[0]*K,[0]*K]
    bounds=[[(0,0,0)],[(0,0,0)]]
    start=peak=0
    for n in lens:
        part=counts(seq[start:start+n])
        start+=n
        for side,sign in enumerate((1,-1)):
            z=[]
            for k,y in enumerate(part):
                if pad is None:
                    charge=(y-n//2)*K-n*k-(n%2)*(K//2)
                    peak=max(peak,abs(charge))
                else:
                    h,j=divmod(k+sign*pad,K)
                    charge=y*l-n*(acc[j]+h*l)
                z.append(max(v[side][j%K] for j in (k-1,k,k+1))+sign*charge)
            v[side]=z
            bounds[side].append((start,min(z),max(z)))

    def up(x,y):
        return -(-x//y)

    u=r=0
    for data in bounds:
        end=data[-1][2]
        mul,slope=(l,end) if pad is None else (1,up(end,l))
        h=[y*mul-x*slope for x,lo,hi in data for y in (lo,hi)]
        u=max(u,max(h)-min(h))
        r=max(r,slope)
    M=10**6
    mean=up((max(abs((2*x-l)*K-2*l*i) for i,x in enumerate(acc))+2*l)*M,2*l*K)
    if pad is None:
        slope=up(18*L*M,10*b)
        fixed=up((up(u,l*K)+2+up(peak+L,K)+1+(L+1)//2)*M+L*slope,b)
        return up((r+l)*M,l*K)+fixed+slope,fixed
    fixed=up((up(u,l)+1+2*L)*M,b)
    rate=up(r*M,l)
    return mean,up((pad+2)*M,K)+fixed+2*rate,fixed,rate


def audit(scan,paths):
    assert subprocess.check_output([scan]).split()==[b"checked",b"11296",b"representatives"]
    cases=[(1663,262755,1,831),(315443,315444,288713,1020),
           (585225,585226,1,18360),(31033,279298,1,3879)]
    for m,b,a,l in cases:
        assert gcd(m,a)==1 and (b-1)%m==0 and pow(2,l,m)==1
        x=(m,b,a,l)
        raw=subprocess.check_output([scan,*map(str,x)])
        fee,fixed,mean=map(int,raw.split())
        assert (fee,fixed)==independent(x,9 if b<524288 else 8)
        assert mean==independent(x,7,2)[0]
    for bits,pad,reps in ((9,3,1),(10,9,4),(11,23,2)):
        seq=[(m,b,a,l*reps) for m,b,a,l in cases[:2]]
        seq+=[(m,b,m-a,l) for m,b,a,l in seq]
        lines=batch(paths,seq,(bits,1,pad)).splitlines()
        assert lines[:2]==lines[2:]
        for x,y in zip(seq,lines,strict=True):
            assert tuple(map(int,y.split()))==independent(x,bits,pad)
    print("Orbit products, ordered bins and repeated periods passed.",flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid",action="store_true")
    parser.add_argument("--audit",action="store_true")
    parser.add_argument("--jobs",type=int,default=min(14,os.cpu_count() or 1))
    args=parser.parse_args()
    if args.jobs<1:
        parser.error("Choose at least one worker.")
    scalar()
    if not (args.grid or args.audit):
        return
    with TemporaryDirectory() as temp:
        def compile_check(name):
            exe=Path(temp)/(name+(".exe" if os.name=="nt" else ""))
            build(exe,name+".c")
            return exe
        scan=compile_check("ordered_scan")
        paths=compile_check("relative_paths")
        audit(scan,paths)
        if args.grid:
            run(scan,paths,args.jobs)


if __name__=="__main__":
    main()
