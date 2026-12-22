"""Check the shortened final comparison independently with octal integers."""

from collections import Counter

B = 8**4
labels = {1: {1, 2, 4}, 2: {3, 5, 6}}
targets = {1: {(39, 5), (44, 7), (47, 3)}, 2: {(378, 5), (405, 12), (416, 2)}}


def digits(x):
    if x < 0:
        raise ValueError(x)
    return sum(map(int, oct(x)[2:]))


def direct(a, width, h):
    P = 8**h
    H = 7*h
    I = P-width
    counts = Counter()
    for r in range(106):
        if (a-2-r) % 7 not in labels[a]:
            continue
        # Iterate the physical river in the last block. No local digit formula.
        Z = I*P+width+r
        for i in range(I, P):
            w = (i+1)*P-1-Z
            if not 0 <= w < P:
                raise ArithmeticError((h, i, Z, w))
            Z += digits(Z)+P-H-a
            if Z < (i+1)*P:
                counts[(P-i-1, (i+1)*P-1-Z)] += 1
                break
        else:
            raise ArithmeticError((a, r))
    return counts


if __name__ == "__main__":
    for a in (1, 2):
        sample = direct(a, 2*B, 6)
        if set(sample) != targets[a] or sample != direct(a, 2*B, 13):
            raise ArithmeticError(sample)
        print(a, sorted(sample.items()))
    shorter = direct(2, B, 6)
    if set(shorter) - targets[2] != {(2366, 12)}:
        raise ArithmeticError(shorter)
    print("extra exit at width 4096", shorter[(2366, 12)])
