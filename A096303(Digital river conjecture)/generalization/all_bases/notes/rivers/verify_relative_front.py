"""Arithmetic checks for RelativeFront and AllRadixCount.

The log-scale computations use synthetic values of log(b), not digit words
with this many places. The counting inequalities use integer arithmetic.
"""
from collections import Counter
from fractions import Fraction as Fr
from math import ceil, floor, log


def exponent_tests(counts):
    # Test only sign and relative-size comparisons, using rational fractions.
    for den in (100, 500, 2000, 10000):
        delta = Fr(1, den)
        nu = eta = delta/100
        for r in (Fr(1, 1000), Fr(1, 50), Fr(1, 3), Fr(4, 5), Fr(99, 100)):
            error = r*delta/10
            for num in range(1, 67):
                beta = Fr(num, 100)
                up = ((beta+delta)*r-error)/(beta+nu+error)
                low = 1-((beta-delta)*r+error)/(beta-nu-error)
                assert up >= (1+delta/2)*r
                assert (1-4*eta)*up >= (1+delta/4)*r
                assert low >= 1-(1-delta/2)*r > 0
                counts["exponents"] += 1


def scales(counts):
    # Work with natural logs throughout. No huge integer power is computed.
    for L in (10**20, 10**30, 10**50, 10**90):
        S = log(L)
        sigma = (S/L)**(1/3)
        log_eps = -5*S/12
        log_kappa = log_eps-log(20)
        log_margin = log_eps-log(4)
        log_tau = 2*log_margin
        assert log_eps < log(sigma)
        assert -2*log_kappa-2*S < -S
        for h in (ceil(300+6*S), ceil(300+6*S)+20):
            assert 2*log(h)+log_tau < log_margin
            assert -(h-2)*log(2) < log_margin
            assert L/4+3*(h-2)*log_tau > 0.12*L
            for eta in (0.001, 0.004, 0.009):
                assert (h+1)*(log_tau-log(32)) > log(100)-eta*L
                assert log(5)+eta*L < log_kappa+3*eta*L
                counts["orders"] += 1


def variable_charges(counts):
    for b in (10**6, 10**10, 10**30):
        for inv in (2, 4, 8, 32, 64):
            T = Fr(1, inv)
            K = b//5000
            for s in (50, 100, 500):
                delta = Fr(1, s)
                cut = ceil((1-2*delta)*T*b)
                upper = floor((1+delta)*T*b)+3
                long_count = upper-cut+1
                loss = min(cut-3, K)
                assert loss >= T*b/5000
                assert long_count <= 4*delta*T*b
                assert long_count <= 20000*delta*loss
                for a in (2, cut-1):
                    d = b-12
                    hor = d-a
                    for w in ((1-delta)*T*b, T*b, (1+delta)*T*b):
                        wprime = w-a+1
                        assert wprime >= delta*T*b
                        assert hor-wprime == d-w-1 >= Fr(b, 5)
                        counts["translated horizons"] += 1
                counts["variable charge"] += 1
        for length in range(1, 2000):
            assert min(length, b)*K <= b*min(length, K)
            counts["short chains"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    exponent_tests(stats)
    scales(stats)
    variable_charges(stats)
    print(dict(stats))
