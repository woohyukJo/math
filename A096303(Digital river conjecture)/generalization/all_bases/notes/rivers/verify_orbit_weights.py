"""Scalar checks for OrbitWeights. The two intervals below cover 0 <= mu <= 1."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_crossing_potential import log_bounds, partial

LIMIT = Q(".973")
Q0, J = 300000, 2048
H = sum(Q(1,i) for i in range(1,J+1))


def parameters():
    assert Q(3*24**2,2)+22*24+3<=1400
    assert 2**23-1>60*24**2
    assert log_bounds(1+Q(2**24,20))[1] < Q("13.65")
    assert Q("13.65")+1+LIMIT/15<15
    assert Q(20*15,16)==Q("18.75")>log_bounds(Q(Q0))[1]+4
    assert log_bounds(Q(Q0,4))[0]>2
    assert log_bounds(Q(2*J))[0]-H>Q(".01")
    assert 2*J/(1+H)>440
    scaled = (LIMIT+Q(2*J,Q0))/(1+H)
    assert scaled<Q(".108") and Q("1.4")*scaled+Q(6,Q0)<Q(".16")
    assert 1/partial(Q(18))<Q(1,10**6)
    assert Q(1,440)/(1-Q(1,10**6))+2/partial(Q(".70"))<1
    assert 1-Q(".16")+Q(1,3)>1+Q(1,10**6)
    assert LIMIT+Q(2,Q0)<1 and log_bounds(Q(3))[0]>1
    assert Q("18.75")-LIMIT-Q(2,Q0)>log_bounds(Q(Q0))[1]+1
    assert (1-Q(".02")/Q0)*(1+Q("2.02")/Q0)>1
    assert log_bounds(Q(8,3))[0]-Q(5,8)*log_bounds(Q(5,3))[1]>Q(".6615")
    assert Q(5,8)+Q(".6615")<log_bounds(Q(Q0))[0]+1


def margin(mu,second):
    a=1+log_bounds(Q(J))[0]+Q(".98")/Q0-Q(J,Q0)*(4+log_bounds(Q(Q0,J))[1])
    chord=Q(".6615")+Q(5,8)*mu-Q("2.02")/Q0
    lower=(a+mu+(H-1)*chord)/(2*H) if second else (a+mu)/(H+1)
    upper=LIMIT*(15+mu+Q(1400,Q0))/(15+LIMIT)
    upper+=Q(".70")*(mu+Q(2*J,Q0))/(1+H)+Q(5,2*Q0)
    return lower-upper


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parameters()
    for side,ends in ((False,(Q(0),Q(".521"))),(True,(Q(".521"),Q(1)))):
        for mu in ends:
            v=margin(mu,side)
            print("second line",side,"mu",mu,"slack in millionths",v*10**6//1)
            assert v>Q(".0007")
