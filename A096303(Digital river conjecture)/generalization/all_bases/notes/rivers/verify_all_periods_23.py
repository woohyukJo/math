"""The displacement, sign and period-transfer scalars for AllPeriods23."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_crossing_potential import log_bounds
from verify_outer_periods import B, BETA, SIGMA, margin, parameters, rotated, launch
from verify_phase_energy import B as GRID_BASE
from verify_joined_windows import joined


def drops():
    d = Q(".015")
    left,right = Q(".581")-2*d,Q(".582")+2*d
    dl = left-log_bounds(1+left)[1]
    dh = right-log_bounds(1+right)[0]
    assert dl>Q(".111") and dh<Q(".135")
    assert Q(".082")+d<Q(".10") and Q(".081")-d+1-dh>Q(".92")
    assert Q(".082")+d+Q(".1")<Q(".5")-d
    assert Q(".082")+d+1-dl+Q(".1")<Q("1.5")-d
    factor = 1+(1-2*d)/right
    for k,s in ((3,Q(".096")),(6,Q(".006"))):
        assert (factor**k-1)*s>1
        assert factor**(k-1)*(1+left)*s>1+s-dl
    assert Q(".096")+Q(".006")<dl
    assert Q(".5")-d>Q(1,3)
    assert dh*(1+2*d)/4 < Q(".066")
    assert Q(".031408")+d<Q(".047")
    assert Q(".5")+d+Q(".047")<Q(".85")
    assert Q(".047")-1 < -Q(".5")-d
    assert Q(".0163")-d>3*Q(".000178")+Q(52,B)


def transfer():
    assert B==GRID_BASE==2**23 and SIGMA==Q(".970")
    assert Q("3.07")+Q(".5")+Q(".015")<Q("3.60")
    assert Q("3.60")*BETA<Q("3.62")
    assert Q("2.72")*isqrt(B)/Q("3.62")>=2000
    assert Q("1.013")*4000/3997<Q("1.014")
    assert 11+Q("3.60")+Q(1,3)<15
    assert 14*15+15*Q("1.013")<230
    k = Q("1.014")*Q("3.62")/(2*Q("2.72"))
    assert Q("2.72")+BETA*4*k < Q("5.44")
    assert BETA*(4*460+711)+1<2600
    rate=k/isqrt(B)+Q(460,B)
    assert 3*rate<Q(".003") and rate+Q(711,B)<Q(".001")
    assert Q(".047")+Q(".003")+Q(3,B)<Q(".07")
    assert 505*B < B**4//4 and 16*B**3+1<20*B**3
    assert 3*24**2//2+22*24+44+52 <= 1500 and 52+34<120
    assert joined()<Q(".0244")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    drops()
    assert launch(3)==Q(".000178")
    rotated()
    transfer()
    parameters()
    for second,ends in ((False,(Q(0),Q(".520"))),(True,(Q(".520"),Q(1)))):
        for mu in ends:
            assert margin(mu,second)>Q(".0022")
    print("Profile, transfer and weight checks passed.")
    print("Run verify_phase_energy.py --grid to evaluate the 78 intervals.")
