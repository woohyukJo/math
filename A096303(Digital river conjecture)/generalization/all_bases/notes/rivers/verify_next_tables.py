"""Local computations at successive tables. No assertion about which tags occur."""

from collections import Counter
from itertools import product
from random import Random

from verify_exit_stream import digit_sum as s


def transition(b, rng, counts):
    D = b-1
    for _ in range(40):
        h = rng.randrange(125, 240)
        P, H = b**h, D*h
        for t in (1, min(3, b-2)):
            C = rng.randrange(-D, D+1)
            B = C-t
            a = P-H-B-D
            boundary = P**2*b
            Y = boundary-t*P**2
            for j in range(t+1):
                X = Y+(j-1)*P**2
                assert a+s(X, b) == P-H-C+j
                counts["coefficients"] += 1
            # Use the last two blocks, whatever the earlier prefix.
            Y = boundary-P**2
            tau = rng.randrange(1, 10)
            w = rng.randrange(2*D)
            first = Y-tau*P-1-w
            X = first
            x = H-1-(B+1)-w-s(w, b)-s(tau, b)
            for u in reversed(range(tau)):
                assert X < Y
                X += s(X, b)+a
                assert X == Y-u*P+x
                if u:
                    x += s(x, b)-B-1-s(u-1, b)
            assert x >= 0
            chi = (x+P-H-B) % D
            assert chi == (pow(2, tau, D)*(first+a)) % D
            counts["hit inputs"] += 1
            for off in (x, rng.randrange(D)):
                X = Y+off
                chi = (X+a) % D
                y = H+B-1-off-s(off, b)
                X += s(X, b)+a
                assert X == Y+P-1-y
                assert (y+B-1+2*chi) % D == 0
                if y < 0:
                    R = off+s(off, b)-H-B
                    assert -1-y == R
                    y = H+B-2-R-s(R, b)
                    assert X+s(X, b)+a == Y+2*P-1-y
                    assert (y+B-2+4*chi) % D == 0
                    counts["negative launches"] += 1
                else:
                    counts["positive launches"] += 1
                # Both deadline types have the same total number of ordinary steps.
                for lead in (0, tau):
                    assert (pow(2, P+1-lead, D)*pow(2, lead, D)*chi
                            -pow(2, P+1, D)*chi) % D == 0
                    counts["phase totals"] += 1


def paths(ell, counts):
    # Rotate the phase index, keep the unmarked paths as unrestricted possibilities.
    for shift in range(ell):
        for first in product((-1, 0, 1), repeat=ell):
            for second in product((-1, 0, 1), repeat=ell):
                pos = 0
                neg = 0
                labels = []
                for i in range(ell):
                    k = (i+shift) % ell
                    j = (k+shift) % ell
                    final = second[j] if first[k] != 0 else 0
                    labels.append(final)
                    pos += final == 1
                    neg += final == -1
                self_consistent = max(sum(t in (0, chosen) for t in labels)
                                      for chosen in (-1, 1))
                assert self_consistent == ell-min(pos, neg)
                counts["two tables"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    random = Random(71)
    totals = Counter()
    for base in range(4, 31):
        transition(base, random, totals)
    for n in range(2, 6):
        paths(n, totals)
    print(dict(totals))
