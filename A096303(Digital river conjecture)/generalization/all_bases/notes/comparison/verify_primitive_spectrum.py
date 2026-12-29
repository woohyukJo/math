"""PrimitiveSpectrum. Reuses the coherent integer grid and the recorded tail bounds."""
import argparse
from fractions import Fraction as Q
from math import isqrt
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_crossing_potential import log_bounds
from verify_coset_energy import UP
from verify_frequency_grid import PI, build
from verify_coherent_spectrum import (MODES, S, HALF, K, upper, ceil_cost, prepare,
                                      estimate, motions, outer, spectrum, tails)

B = 3*2**22
ROOT = isqrt(B)
ROWS = ((1,2,4067),(2,3,4087),(3,4,4165),(4,5,4315),
        (5,6,4265),(6,8,4170),(8,12,4218),(12,16,4172),
        (16,20,4213),(20,24,4079),(24,32,4134),(32,40,4130))


def mean_bounds(top):
    top = Q(top)
    if top==2:
        return upper(4/Q(B)),upper(UP*K*8/B),upper(UP*K*8/B)
    h = int(ROOT/(top-1))
    mu = (top-1)/ROOT
    d = 2*top/B+(Q(1,h)+mu*(log_bounds(Q(h))[1]+Q(".81")+Q(1,30*h*h)))/PI
    ds = UP*K*(mu+2*top/B)
    rms = Q(13577,1000)*mu+UP*K*2*top/B
    return upper(d),upper(ds),upper(rms)


def check_interval(params,tab,report=False):
    a,b,cap = params
    p,top = Q(a),Q(b)
    d,ds,eps = mean_bounds(top)
    assert d<Q(".023")
    tables = {mode:prepare(t,top) for mode,t in tab.items()}
    tests = []
    # Extra step rate. The multiplier of this rate is at most two.
    step = ceil_cost(2*(Q(12,ROOT)-Q(12,4096)))
    for i in range(-307,307):
        l,r = Q(i,100),Q(i+1,100)
        if l>Q(".082")+d and r<Q(".937"):
            continue
        for motion in motions(l,r,d,ds,eps):
            lo,hi = motion[:2]
            h = max(HALF+d-lo,hi+Q("1.5")+d)
            value,who = min(estimate(tables,m,motion,d,eps) for m in MODES)
            # Count .373*(h+1/3)*ROOT/4096 in the normalized intercept.
            z = value+step-int(S*Q(".373")*(h+Q(1,3))*(1-Q(ROOT,4096)))
            assert Q(".373")*(h+Q(1,3))<Q("1.91")
            mode = who[0]
            if motion[-1]==0:
                # Space feedback, if selected, excludes this fixed cost.
                assert min(t[2] for t in tables[mode])>S
            tests.append((z,i,who))
    worst=max(tests)
    if report:
        print("P",a,b,"charge in millionths",worst[0],"cell",worst[1],flush=True)
    return worst[0]


def constants():
    assert ROOT==3547
    assert Q(13577,1000)**2>2*UP*K/3
    assert Q(4315,100)/ROOT+Q(260,B)<Q(".013")
    assert Q("42.15")/ROOT<Q(".012") and Q("42.15")/(ROOT*Q("1.48"))<Q(".01")
    assert Q(".373")*PI*3500>4096
    assert ROWS[0][0]==1 and ROWS[-1][1]==40
    assert all(a[1]==b[0] for a,b in zip(ROWS,ROWS[1:]))
    for _,p,cap in ROWS:
        assert cap<=4315 and mean_bounds(p)[0]<Q(".023")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", action="store_true", help="compute the three spectra")
    parser.add_argument("--jobs", type=int, default=min(12,os.cpu_count() or 1))
    parser.add_argument("--masks", action="store_true", help="check C exclusion masks")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    if args.jobs<1:
        parser.error("Choose a positive number of workers.")
    constants()
    tails()
    if not (args.grid or args.masks):
        return
    result = {row:{} for row in ROWS}
    with TemporaryDirectory() as folder:
        exe = Path(folder)/("coherent.exe" if os.name=="nt" else "coherent")
        build(exe, "coherent_spectrum.c")
        assert subprocess.check_output([exe]).strip() == b"1365 masks passed"
        print("All exclusion masks passed.",flush=True)
        if not args.grid:
            return
        for mode in MODES:
            t = spectrum(exe,args.jobs,mode)
            for row in ROWS:
                a,b,_ = row
                result[row][mode] = outer(t,Q(a),Q(b))
            del t
    for row,t in result.items():
        assert check_interval(row,t,True) <= row[2]*10000
    print("All cost intervals passed.")


if __name__=="__main__":
    main()
