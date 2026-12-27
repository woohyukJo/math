"""Two block clocks and the subsequent row correction on finite examples.

The coefficients here are trial integers. Only the listed trajectories are
tested, with no inference about their eventual tables or the full radix.
"""
from collections import Counter
from itertools import product


def digit_table(b, P):
    sums = [0]*P
    for x in range(1, P):
        sums[x] = sums[x//b]+x % b
    return sums


def exit_block(x, d, P, sums):
    n = 0
    while x < P*P:
        x += d+sums[x//P]+sums[x % P]
        n += 1
    return n, x-P*P


def cases(b, p, C, jmax, count):
    P, D = b**p, b-1
    H, i0, q = D*p, (P+4)//5, b-2
    m = D
    while m % 2 == 0:
        m //= 2
    assert 100*b*max(jmax, m) <= P
    sums = digit_table(b, P)
    assert sums[q+1] == sums[q]+1
    d = P-H-C-1-sums[q]
    images = {}
    for j, u in product(range(jmax+1), range(m)):
        i = i0+j
        x = i*P+u
        initial = (q+x+d) % m
        if not initial:
            continue
        n1, y = exit_block(x, d+sums[q], P, sums)
        n2, z = exit_block(y, d+sums[q+1], P, sums)
        assert n1 == P-i and y <= 2*H
        assert n1+n2 == 2*P+1-i
        assert (z+q+2+d) % m == pow(2, n1+n2, m)*initial % m
        index = initial*pow(2, -j, m) % m
        assert images.setdefault(index, z) == z
        count["two blocks"] += 1
    assert len(images) == len(set(images.values())) == m-1
    images = {}
    for kind in (0, 1):
        for i in range(2*m):
            x = i if kind == 0 else P-m+i
            initial = (x+P-H-C) % m
            if not initial:
                continue
            n, z = exit_block(x, P-H-C, P, sums)
            assert n == P+1-kind
            phase = pow(2, n, m)*initial % m
            assert images.setdefault(phase, z) == z
            count[("small", "near power")[kind]] += 1
    Q = P//b
    for a in range(4):
        for i in (0, 1, Q//2, Q-2, Q-1):
            assert sums[a*Q+i] == a+sums[i]
            assert sums[a*Q+i+1] == a+sums[i+1]
            count["signed clock prefixes"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    total = Counter()
    for args in ((11, 4, 1, 7), (11, 4, 2, 6), (12, 4, 2, 4), (15, 4, 1, 4)):
        cases(*args, total)
    assert total["two blocks"] == 140
    assert total["small"] == total["near power"] == 48
    print(dict(total))
