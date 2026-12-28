"""Weight and launch inequalities in ShortProfiles, independent of the phase list."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "comparison"))
from verify_digit_profile import activation, first_hits, width_series
from verify_profile_transfer import constants


def row(p, t, J, r_micro, upper_micro, u, hits, P=2**20):
    B, top = 2**p, 2**t
    r = Q(r_micro, 10**6)
    w1 = Q(".04") if J == 5 else Q(13, 72)
    a = Q(1, 2*t) if J == 5 else Q(".04")
    for level in hits[:J-1]:
        required, s, n = activation(B, level, 2)
        assert Q(required-1, B)+Q(2, B-1) < r and 2*n < B//10
    widths, E = width_series(B, w1, J)
    assert max(widths) < Q(".181")
    w = Q(upper_micro, 10**6)
    assert widths[-1] < w
    er = r+E+Q(1, B)
    assert J*er < a and (J-1)*er < Q(".004")
    omega = a-(J-1)*er
    assert Q(1, 8)+(J-1)*er < Q(".13")
    # Complete-cycle graph bound and loss of two integer roundings.
    loss = Q(9, P)+Q(1280, B)
    assert loss < Q(1, t)-Q(1, 2**t-1)
    dy, eta = constants(B, P)
    assert 10*dy < r
    assert r-Q(2, B-1) > Q(".95")*r
    assert Q(".95")*r/(2+r)/4 > r/10
    assert dy < Q(".001")
    assert Q(1, 6)+eta+Q(10, B) < Q(".17")
    assert Q(".13")+w+r+eta+Q(20, B) < Q(".14")
    gap = omega-r-eta-loss-Q(18, B)
    assert gap > 0 and (1+gap*u/4096)**4096 > 1+top/u
    exponent = u*(w+r+2*eta+Q(29, B)+Q(1, P))
    assert exponent < Q(".475")
    assert u >= 90 and Q(".5")+Q(".17")+Q(10, B) < Q(".68")
    assert (100*(J+1)+5)*B < B**J//4
    assert 16*B**3+1 < 4*B**(J-1)
    assert Q(4, B-1)+Q(1, B) < Q(6, B)
    assert w+Q(4, B) < Q(".01")
    assert B*(1-Q(1, B))*r > 2
    print("range, level, upper weight in ten-thousandths", (p, t), J,
          -(-exponent*10000//1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    z = (1-Q(".475")/4096)**(-4096)
    assert z+Q(".001") < 1+1/z
    assert (1+Q(90, 4096))**4096 > 1000
    low, high = first_hits(2**28), first_hits(2**30)
    row(28, 30, 5, 170, 38, 1000, low)
    row(28, 30, 6, 700, 318, 425, low)
    row(30, 48, 5, 90, 31, 2700, high)
    row(30, 48, 6, 260, 310, 725, high)
