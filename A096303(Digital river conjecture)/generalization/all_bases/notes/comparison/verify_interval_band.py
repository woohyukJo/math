"""Unified finite tests for 2**18 <= b < 2**27.

The plain command checks the scalar estimates. --counts tests which
denominators are covered before constructing phase sequences. --grid
also generates and checks the remaining orbits and runs the fixed grids.
--upper proves [2**22,2**27) alone without constructing ordered phase lists.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from functools import cache
from math import gcd, isqrt
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

from verify_frequency_grid import build
from verify_phase_blocks import weights
from verify_ordered_scan import audit, batch
from verify_crossing_potential import log_bounds
from verify_run_spacing import test as spacing, RADII
from verify_poisson_bound import check as poisson
from verify_slow_digits import check as slow_digits
from verify_return_growth import direct as direct_counts, launch as growth_launch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"rivers"))
from verify_spacing_bounds import short_bound
from verify_digit_profile import first_hits, activation

ROOT = 2**18
TAIL = 2**22
END = 2**23
PART = 2**14
UNIT = 10**6
TOP = 1536
DELTA = 115
EXPONENTS = range(18,23)


def up(x):
    return -(-x//1)


@cache
def logq(x):
    exact = log_bounds(Q(x))
    return (Q(exact[0]*10**12//1,10**12), Q(up(exact[1]*10**12),10**12))


def price(e,small,wide=False):
    b = 2**e
    q=b//(256 if small else 64)
    sig=Q(810+30*(e-18) if small else 900+15*(e-18),1000)
    if wide:
        q=17*b//512
        sig=Q((930,945,956,964,970)[e-18],1000)
    j=(isqrt(6400*q)+q)//160
    assert 5<=j<=q//20
    n=short_bound(e+1)
    H=sum(Q(1,i) for i in range(1,j+1))
    a=1+logq(j)[0]+Q(".98")/q-Q(j,q)*(4+logq(Q(q,j))[1])
    assert sig<1-Q(2,q) and sig<(Q(".38")-Q(10,q))*(1+H)/Q("1.388")-Q(2*j,q)
    assert Q(14*17,15) > logq(q)[1]+4 and Q("12.92")+1+Q(1,14)<14

    def lines(u):
        v=Q(".694")*(u+Q(2*j,q))/(1+H)+Q("4.5")/q
        d=Q(".6615")+5*u/8-Q("2.02")/q
        return (a+u)/(1+H)-v,(a+u+(H-1)*d)/(2*H)-v

    lo,hi=lines(Q(0)),lines(Q(1))
    x=lo[0]-lo[1]
    y=hi[1]-hi[0]
    assert x>0 and y>0
    for mu in [Q(0),x/(x+y),Q(1)]:
        E=max(lines(mu))
        assert 0<E<14 and 14*E>sig*(14+mu+Q(n+3,q)-E)
    return q,sig,n


def launch(e,k):
    # The earlier upper bounds are retained at e>=22, k=3 for the
    # fixed grids shared with LongPeriods and JointBand.
    trial=growth_launch(e,k)
    assert 0<trial[0]<trial[1]<trial[2]<2500
    if k==3 and 22<=e<=26:
        old=(163,737,1310) if e==22 else (163,1007,1850)
        assert all(a<=b for a,b in zip(trial,old,strict=True))
        return old
    return trial


def drops(i):
    """Upper first width, and the permitted sum of the two location shifts."""
    d=Q(i,1000)
    u,v=Q(".581")-2*d,Q(".582")+2*d
    lo=u-logq(1+u)[1]
    hi=min(Q(".181"),v-logq(1+v)[0])
    l=1+(1-2*d)/v

    def rad(j):
        return max(1/(l**j-1),(1-lo)/((1+u)*l**(j-1)-1))

    a=[up(UNIT*hi)]
    for k in range(3,9):
        charge=lo-rad(k)-rad(2*k)
        a.append(max(0,charge*UNIT//1) if rad(k)<Q(".1") else 0)
    return a


@cache
def payload():
    result=[]
    for weight,real in weights():
        result.extend((weight,real))
    for e in EXPONENTS:
        for k in range(3,9):
            result.extend(launch(e,k))
    for i in range(DELTA+1):
        result.extend(drops(i))
    assert all(0<=x<UNIT for x in result)
    return (" ".join(map(str,result))+"\n").encode("ascii")

def scalar():
    from verify_three_levels import inverse

    inverse()
    spacing()
    poisson()
    slow_digits()
    assert [direct_counts(e) for e in range(18,22)] == [
        (26,184,927),(27,200,1057),(28,218,1200),(29,235,1357)]
    assert max(direct_counts(e)[-1]*500 for e in (20,21)) < (1<<20)
    assert 405+2*1357+50 < (1<<20)//250
    assert 23**2*60 < ROOT-1 and short_bound(23)==428
    assert Q(".05")*46 < 3
    assert Q("2.35")+Q("1.05")/192 < Q("2.36")
    assert Q(1,6)+Q("2.36")/192+Q(80,ROOT)<Q(".18")
    assert Q(1,4*192)+Q("4.2")/(4*192**2)<Q(".003")
    assert Q(".181")/9+Q(72,ROOT)<Q(".021")
    # PrimitiveReward, R=floor(sqrt b), K=4 floor(sqrt R).
    lo=Q("3.14159")
    R=512
    assert Q(ROOT,ROOT-1)*4/Q("22.62")*(Q(1,3)+(Q("1.5")+logq(2*R/lo)[1])/lo)<Q(".5")
    assert Q(10,9)*Q(ROOT,ROOT-1)**2 < Q("1.112")
    assert (Q("1.5")+logq(212/lo)[1])/lo < Q("1.83")
    X=Q(".021")
    E=X+(10+logq(ROOT)[1])/ROOT
    assert Q(ROOT,ROOT-1)+1/(1-E)<Q("2.03") and (10+logq(ROOT)[1])/(1-E)<30
    # Complete periods starting at P=16.
    r=Q(ROOT,16*(ROOT-1))
    E=Q(1,64)+(10+logq(ROOT)[1])/ROOT
    assert Q(ROOT,4*(ROOT-1))+16*r*r/(6*(1-r))+1/(4*(1-E))<Q(".55")
    assert (10+logq(ROOT)[1])/(1-E)<30
    # DiscountedMotion and the price for the two unmatched ends.
    assert Q(56,6*R)<Q(".5") and 360*Q("3.14160")<6*R
    h=Q(1,6*R)
    smoother=h/3+Q("5.4")*h*h
    assert Q(".492")+2*smoother+Q(48,ROOT)<Q(".5")
    assert 2*Q(".020")+smoother+Q(13,ROOT)<Q(".05")
    assert 2*Q(".067")+smoother+Q(13,ROOT)<Q(".16")
    assert Q("4.57")+Q(".020")+Q(".5")+Q(8,ROOT)<Q("5.1")
    # Location of a matched empirical field.
    for speed,shift,rad in [(3,"1.30","1.26"),(5,"2.80","3.18")]:
        u=Q(shift)/25+Q(60,ROOT)
        assert Q(rad)+u+Q("1.5")+Q(".115")<speed
        assert Q(speed,2)-Q(1,4)+Q(speed,4*25)+Q(".0005")<Q(shift)
    assert Q(".25")+Q(6,4*25)+Q(12*1536,ROOT)<1
    assert Q(1,6)+Q(".1")<Q(".5")-Q(".115")
    assert Q(".5")+Q(".17")+Q(".160")<Q(".85")
    assert Q(".160")+Q(".018")+Q(3,ROOT)<Q(".18")
    assert Q(".160")+Q(".17")<Q(".5")
    assert (Q("3.16")+Q(".5")+Q(".17"))*Q(ROOT,ROOT-1)<4
    assert Q("3.16")+Q(".5")+Q(".17")<Q("3.89")
    assert Q(".067")+Q(".078")+Q("3.5")<Q("3.65")
    assert Q(700,697)*Q(4,2)<=Q("2.01")
    assert Q(700,697)*Q("1.86")<=Q("1.87")
    assert Q(2)+Q(".17")+Q(8,ROOT)<Q("2.25")
    assert Q("3.65")*Q(ROOT,ROOT-1)<Q("3.72")
    assert Q(".0036")+Q(72,ROOT)<Q(".01")
    assert 11*Q(".018")+Q(".007")<1
    # Direct profile, in the two path tests.
    for d in (Q(".04"),Q(1,6)-Q(".082"),Q(".1")):
        assert min(Q(1,6),Q(".082")+d)+Q(".0144")-d/30+Q(80,ROOT)<Q(".18")
    assert Q(".0156")+Q(60,ROOT)<Q(".016")
    cases = [(None, Q(".0156"),13,Q(".124"))]
    for nu,seed,low,high in ((12,".154","0",".04"),(11,".181",".04",".10")):
        for d in (Q(low),Q(high)):
            cases.append((d,Q(".006")+nu*Q(".0007")-d/30,nu,Q(seed)))
    best=Q(1)
    for e,(nr2,nr3) in zip(EXPONENTS,RADII,strict=True):
        b0=1<<e
        levels=first_hits(b0,2,depth=e-5,parts=32,
                            initial_gain=lambda x,b:b*x//(2*b+x))
        for row,limit in zip(levels,(nr2,nr3),strict=True):
            value,_,n=activation(b0,row,1)
            assert Q(value,b0)+Q(2,b0-1)<Q(limit,b0) and n*100<b0
        assert Q(nr2+2*nr3+52,b0)<Q(1,48)
        price(e,True)
        price(e,False,wide=True)
        q,sig,n0=price(e,False)
        for d,w,nu,seed in cases:
            for b in (b0,2*b0):
                eta=w+Q(60,b)
                for t in (Q(0),seed/(nu+1)):
                    height=(Q(".458") if d is None else Q(7,16)-d)-w-Q(".0033")
                    g=height+nu*t-eta-Q(nr2+2*nr3,b0)-Q(100,b)
                    z=t+Q(nr3,b0)+2*eta+Q(n0+100,b)
                    n=max(Q(q),b*z/sig)
                    assert b>=17*n and logq(1+n)[1]<Q("12.92")
                    best=min(best,g-n*logq(1+n)[1]/b)
    print("Moving margins in billionths",best*10**9//1)
    assert best>0
    assert 5*END*2**31 < 2**57 and 48*END**2 < 2**63
    assert len(payload())>0
    print("All five radix lengths and all weight conditions passed.",flush=True)

def passed(d,fee,fixed,rate):
    if fixed>3000 or rate>3000 or d>100000:
        return False
    nu=12 if d<=40000 else 11
    return 30*fee+d <= 30*(6000+700*nu)


def relative(paths,cases,raw=None,options=()):
    if not cases:
        return [],Counter()
    if raw is None:
        raw=batch(paths,cases,options)
    rest=[]
    counts=Counter()
    for case,line in zip(cases,raw.splitlines(),strict=True):
        d,fee,fixed,rate=map(int,line.split())
        assert min(d,fee,fixed,rate)>=0 and fee>=fixed+2*rate
        if passed(d,fee,fixed,rate):
            counts[12 if d<=40000 else 11]+=1
        else:
            rest.append(case)
    return rest,counts


def primary(raw,idx,count_only,upper_only=False):
    upper=[]
    high=None
    records=[]
    failures=[]
    rows=[]
    part=None
    for line in raw.splitlines():
        label,*words=line.split()
        a=list(map(int,words))
        if label==b"T":
            m,b,l=a
            assert m//PART==idx and m%2 and 119<m<b and TAIL<=b<END
            assert m+1==b and 5*l<=b<36*l
            upper.append((m,b,l))
        elif label==b"High":
            assert len(a)==6 and min(a)>=0 and high is None
            high=a
        elif label==b"Joint":
            assert a==[idx] and part is None
            part=idx
        elif label==b"Band":
            key,mods,orbits,seen,volume,extra,peak=a
            assert key==len(rows)+1 and 0<=mods<=seen<=orbits<=2*seen
            assert 0<=extra<=seen<=volume
            if key<=5 or count_only:
                assert extra==peak==0
            if key==7:
                assert peak<=15600
            rows.append(a[1:])
        elif label in (b"R",b"S"):
            m,b,x,l,val,z=a
            assert not count_only and m//PART==idx and m%2 and 3<=m<END-1
            assert ROOT<=b<TAIL and (b-1)%m==0 and 0<x<m and 1<=l<m
            assert b<TOP*l and gcd(x,m)==1 and pow(2,l,m)==1
            if label==b"R":
                assert 320*l>b and (val>15600 or z>3000)
                records.append((m,b,x,l))
            else:
                assert 320*l<=b and z>=b
                failures.append(tuple(a))
        else:
            raise AssertionError(line[:100])
    assert len(rows)==7 and part==idx
    lo,hi=idx*PART,(idx+1)*PART
    expected=len(range(max(lo+1,TAIL-1),min(hi,END-1),2))
    assert sum(high)==expected and high[5]==len(upper) and len(upper)==len(set(upper))
    expected_low=PART//2-(idx in (0,TAIL//PART-1)) if lo<TAIL and not upper_only else 0
    assert sum(r[0] for r in rows)==expected_low
    assert rows[5][4]==len(failures) and rows[6][4]==len(records)
    return rows,records,failures,high,upper


def refine(exe,records,counts):
    if not records:
        return []
    # Retain the final state constraint across repeated periods.
    # Try the coarser grid first. Moving the cut does not change the orbit.
    for bits in (10,11):
        mid=(11*(1<<bits))//1000-2
        offsets=[mid]
        for i in range(1,mid+1):
            offsets.extend([mid-i,mid+i])
        for copies in (4,8):
            for pad in offsets:
                if not 1<=pad<min(40,(1<<bits)*15//1000):
                    continue
                for cut in (0,4,2,6,1,3,5,7):
                    trials=[(m,b,a*pow(2,cut*l//8,m)%m,l*min(copies,b//l))
                            for m,b,a,l in records]
                    status=batch(exe,trials,(bits,1,pad))
                    new,extra=relative(exe,records,raw=status)
                    counts.update(extra)
                    if len(new)<len(records):
                        print("Refine",bits,copies,pad,cut,"remaining",len(new),flush=True)
                    records=new
                    if not records:
                        return []
    return records


def run(scan,paths,jobs,count_only,save,upper_only=False):
    data=payload()
    if save:
        save.mkdir(parents=True,exist_ok=False)
    def job(i):
        mode="3" if upper_only else "2" if count_only else "1"
        raw=subprocess.check_output([scan,str(i),mode],input=data)
        if save:
            (save/f"m{i:03}.txt").write_bytes(raw)
        rows,records,failures,high,upper=primary(raw,i,count_only,upper_only)
        second=batch(paths,records) if records else b""
        if records and save:
            (save/f"r{i:03}.txt").write_bytes(second)
        todo,counts=relative(paths,records,raw=second)
        return rows,todo,counts,failures,high,upper
    results=[]
    parts=END//PART
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        # Interleave high and low moduli to spread out the time costs.
        indices=[(i*193)%parts for i in range(parts)]
        if upper_only:
            indices=[i for i in indices if i>=TAIL//PART-1]
        work=[pool.submit(job,i) for i in indices]
        for i,fut in enumerate(as_completed(work),1):
            results.append(fut.result())
            if i%16==0 or i==len(indices):
                print(i,"of",len(indices),"parts complete",flush=True)
    assert len(results)==len(indices) and gcd(193,parts)==1
    aggregate=[]
    for j in range(7):
        row=tuple(sum(r[0][j][i] for r in results) for i in range(5))
        peak=max(r[0][j][5] for r in results)
        if not upper_only:
            print("Lower class",j+1,row,"peak",peak,flush=True)
        aggregate.append(row)
    assert sum(r[0] for r in aggregate)==(0 if upper_only else TAIL//2-2)
    total=tuple(sum(r[4][i] for r in results) for i in range(6))
    upper=sorted(case for row in results for case in row[5])
    assert len(upper)==total[5]
    assert sum(total)==TAIL//2 and total[0]==0
    print("Full denominators",sum(total),"long periods",sum(total)-total[4],total,flush=True)
    if upper_only:
        return upper
    title="Projected lower histogram visits" if count_only else "Lower histogram visits"
    print(title,aggregate[5][3],"ordered visits",aggregate[6][3],
          "active phase representatives",aggregate[5][2]+aggregate[6][2],flush=True)
    if count_only:
        print("Coverage count only. No ordered path or histogram was tested.")
        return
    failed=[case for r in results for case in r[3]]
    pending=[case for r in results for case in r[1]]
    counts=sum((r[2] for r in results),Counter())
    print("Histogram failures",len(failed),failed[:3],flush=True)
    print("Relative tests",aggregate[6][-1],"pending",len(pending),flush=True)
    if save:
        (save/"pending.txt").write_text("".join("%d %d %d %d\n"%x for x in pending))
    pending=refine(paths,pending,counts)
    print("By relative bound",sorted(counts.items()),flush=True)
    assert not pending,pending[:10]
    assert not failed,failed[:10]
    assert sum(counts.values())==aggregate[6][-1]
    print("All lower orbits passed.",flush=True)
    return upper


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit",action="store_true")
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument("--upper",action="store_true")
    modes.add_argument("--counts",action="store_true")
    modes.add_argument("--grid",action="store_true")
    parser.add_argument("--save",type=Path,help="New directory to record the per-part output")
    parser.add_argument("--jobs",type=int,default=min(11,os.cpu_count() or 1))
    args=parser.parse_args()
    if args.jobs<1:
        parser.error("Choose a positive number of workers.")
    scalar()
    if not (args.counts or args.audit or args.upper or args.grid):
        return
    with TemporaryDirectory() as temp:
        def compiler(name):
            file=Path(temp)/(name+(".exe" if os.name=="nt" else ""))
            build(file,name+".c")
            return file
        exe=compiler("ordered_scan")
        path=compiler("relative_paths")
        if args.audit or args.grid:
            audit(exe,path)
        if args.counts or args.upper or args.grid:
            upper=run(exe,path,args.jobs,args.counts or args.upper,args.save,args.upper)
        if args.grid or args.upper:
            from verify_joint_band import run as joint
            from verify_middle_depth import check as middle
            from verify_long_periods import scalar as bounds, grid as projection
            joint(upper,args.jobs)
            middle()
            bounds()
            projection(compiler("long_periods"),args.jobs)
            print("All upper cases passed without ordered phase lists.",flush=True)


if __name__=="__main__":
    main()
