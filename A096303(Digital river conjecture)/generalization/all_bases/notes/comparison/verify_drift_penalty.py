"""The adjusted translate and the graph loss of DriftPenalty."""
from fractions import Fraction as Q
from math import isqrt

B = 2**28


def checks():
    assert Q(B, B-1) < Q("1.002")
    assert (1+Q(24, 8192))**8192 > 2**34
    assert Q(1, 34)-Q(1, B-2)-Q(".54")/128 > 0
    assert Q(".501")+Q(".501")**2/128 < Q(".54")
    assert Q(".501")*(Q(".6")+Q(".34")/32)+Q(".501")**2/32 < Q(".34")
    assert Q(1, 1000)+Q("2.5")*81/isqrt(B)+Q("1.002")/80*Q(".571")+(Q("1.002")/80)**2 < Q(".021")
    E = Q(1, 240)+Q(36, B)
    assert E/(1-E) < Q(".005")
    E = Q(1, 128)+Q(36, B)
    assert Q(1, 4)/(1-E)<Q(".26") and 36/(1-E)<64


def motion():
    for b in range(3, 50):
        D = b-1
        for d in range(D):
            for w in range(b):
                z = d*b-w*D
                for k in range(-4, 5):
                    jump = 1+d+k*D
                    new = ((2*d) % D)*b-((w+jump) % b)*D
                    assert (new-z-(jump-b)) % (b*D) == 0
                    assert (b-w)*D >= (z-d*b) % (b*D)
    print("translate and endpoint bounds passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    checks()
    motion()
