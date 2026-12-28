"""Charge the width on the same orbit as the subsequent pre-hold block."""
from fractions import Fraction as Q


def exp_upper(t):
    return (1-t/4096)**(-4096)


def scalar():
    assert Q(5)*Q(".68") == Q("3.4")
    assert 10000*(1-Q(1, 100))/5 > exp_upper(Q("3.4"))
    assert (1+Q(5, 4096))**4096 > 100
    assert (1+Q(".695")/4096)**4096 > 2
    assert Q(".695")/5 == Q(".139")
    assert Q(".84")**4 < Q(1, 2)
    assert sum(Q(".84")**i for i in range(11)) > 4
    # 10**6 to 2*10**6: Delta=floor(.02b), g_*-c=.4b, N <= 3*21**2.
    assert 2*10**6 < 2**21
    assert (1+Q("11.4")/4096)**4096 > 1+Q(2*10**6, 30)
    assert 30*(Q(".02")+Q(3*21**2+3, 10**6)) < Q(".64")
    assert 30*(Q(".98")-Q(2, 10**6)) > 26
    assert exp_upper(Q(".64"))+Q(1, 100) < 2
    # Old weight test fails for all possible weights, by comparison to exp(-26/b).
    assert Q(10**6, 26)*(1-Q(1, 100)) > exp_upper(Q("10.4"))
    assert 26*(Q(".02")-Q(1, 10**6)) > Q(".519")
    e  = (1+Q(".519")/4096)**4096
    assert e-1/e > 1


def algebra():
    for r in (Q(9, 10), Q(19, 20), Q(49, 50)):
        b = 90
        for delta in range(1, 15):
            n = 2
            U = delta+n+3
            if r**-U+r**(b-delta-2) >= 2:
                continue
            assert r**(-delta-2)+r**b < 1+r
            V = [(1-r**i)/(1-r**b) for i in range(b+1)]
            for m in range(delta+1):
                width = m+2
                assert V[m+1]+r*V[m] < 1
                assert V[width]+V[m+1] < 1
                for v in range(delta-m+1):
                    for j in range(1, n+2):
                        ledger = V[width]+r**(-v-j)*V[delta+j]
                        value = r**(b-width)+r**(-width-v-j)*(1-r**(delta+j))
                        assert (1-ledger)*(1-r**b)==(1-value)*r**width
                        assert value <= r**(b-delta-2)+r**-U-1 < 1


def phases():
    for b in range(11, 50):
        D = b-1
        for j in range(1, 6):
            P = b**j
            for t in (0, P//b, P-1):
                for A in (-3, 0, 14):
                    for w in (-8, 0, 3, P-1):
                        # Tentative update uses the doubled residue in the next row.
                        r = (w-t+A-1)%D
                        new = (2*r+t+1-A+1)%D
                        assert (new-P-t+A-1)%D == 2*r%D
                        assert (new-(t+1)+A-1)%D == 2*r%D
                        # At the block boundary the same depth has cost A-1.
                        assert (w-P+A-1)%D == (w+(A-1)-1)%D


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    scalar()
    algebra()
    phases()
    print("orbit widths, example parameter interval, and hold transitions passed")
