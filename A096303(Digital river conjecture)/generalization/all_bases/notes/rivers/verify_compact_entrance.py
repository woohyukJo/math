"""CompactEntrance. Use --grid to check the finite run bound."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from functools import cache
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_frequency_grid import build
from verify_crossing_potential import log_bounds, partial

N=49
# q, j, 1000*sigma, and 1000 times the division point in mu
ROWS=((160,7,710,248),(256,9,773,316),(400,13,819,361),(512,14,840,385),
      (768,17,867,415),(1000,20,880,430),(1250,23,891,442),
      (1600,27,900,452),(2000,32,909,460),(2500,37,916,468),
      (3000,43,921,473),(4000,53,929,480),(5000,61,934,485),
      (6000,72,938,489),(8000,89,943,494),(10000,107,947,497))


@cache
def scalar():
    assert 1/partial(Q(13))<Q(1,100000)
    assert log_bounds(1+Q(2**18,15))[1]+1+Q(1,11)<11
    assert log_bounds(Q(2))[1]<Q(".694")
    assert log_bounds(Q(8,3))[0]-Q(5,8)*log_bounds(Q(5,3))[1]>Q(".6615")
    assert Q(1,1-Q(1,100000))<2/(1+Q(2,3))
    assert 1-Q(".38")+Q(".38")**2/2-Q(".38")**3/6+Q(1,3)>1+Q(1,100000)
    assert log_bounds(Q(3))[0]>1
    slack=Q(1)
    for q,j,num,cut in ROWS:
        s,u=Q(num,1000),Q(cut,1000)
        assert 160<=q<=10000 and 5<=j<=q//20
        H=sum(Q(1,i) for i in range(1,j+1))
        assert 2*j/(1+H)>3 and log_bounds(Q(2*j))[0]-H>Q(".01")
        size=(s+Q(2*j,q))/(1+H)
        assert size<1 and Q("1.388")*size+Q(10,q)<Q(".38")
        assert 0<s and s+Q(2,q)<1 and 0<u<1
        assert Q(15*11,12)>log_bounds(Q(q))[1]+4
        assert (1-Q(".02")/q)*(1+Q("2.02")/q)>1
        assert log_bounds(Q(q))[0]+1>Q(".6615")+Q(5,8)
        assert log_bounds(Q(q,4))[0]>2
        A=1+log_bounds(Q(j))[0]+Q(".98")/q-Q(j,q)*(4+log_bounds(Q(q,j))[1])
        for side,values in ((0,(0,u)),(1,(u,1))):
            for mu in values:
                chord=Q(".6615")+5*Q(mu)/8-Q("2.02")/q
                base=A+mu
                lower=(base+(H-1)*chord)/(2*H) if side else base/(1+H)
                upper=s*(11+mu+Q(N+3,q))/(11+s)
                upper+=Q(".694")*(mu+Q(2*j,q))/(1+H)+Q(9,2*q)
                slack=min(slack,lower-upper)
    assert slack>Q(".0015")
    print("Weight rows",len(ROWS),"slack in millionths",slack*10**6//1,flush=True)


def grid(jobs):
    with TemporaryDirectory() as temp:
        exe=Path(temp)/("streaks.exe" if os.name=="nt" else "streaks")
        build(exe,"../rivers/orbit_streaks.c")
        def part(i):
            row=tuple(map(int,subprocess.check_output([exe,str(i)]).split()))
            assert len(row)==8 and row[0]==i and 0<=row[5]<N
            return row
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            records=list(pool.map(part,range(32)))
    counts=tuple(sum(r[j] for r in records) for j in range(1,5))
    assert counts==(12174,774321,1459478316,141568106)
    assert max(r[5:] for r in records)==(48,114690,107524)
    print("Radices, tested periods, residues, start indices",counts)
    print("Peak, radix, representative",max(r[5:] for r in records))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid",action="store_true")
    parser.add_argument("--jobs",type=int,default=min(14,os.cpu_count() or 1))
    args=parser.parse_args()
    if args.jobs<1:
        parser.error("Choose at least one worker.")
    scalar()
    if args.grid:
        grid(args.jobs)
