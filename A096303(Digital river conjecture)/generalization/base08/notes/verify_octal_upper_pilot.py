"""Numerical pilot for the octal upper estimates in EightExit sections 2 and 4.

Compute the maximum over each residue from the beginning of the interval,
then check a proposed two-candidate formula against it at every height.
This script supplies no asymptotic claim.
"""
from verify_eight_exit import PH, high

def digits(n):
    return sum(map(int, oct(n)[2:]))


def envelope(size):
    def same(n):
        return n + digits(n)

    exact = []
    for x in range(size):
        best = max(same(x), exact[x-7] if x >= 7 else 0)
        exact.append(best)
        before = x-7*((x % 512)//7+1)
        shortcut = max(same(x), same(before) if before >= 0 else 0)
        if best != shortcut:
            raise ArithmeticError((x, best, shortcut))
    return exact


def verify():
    exact = envelope(8192)
    for a in (1, 2):
        for c, floor in ((a-1, 140), (a, 120)):
            for p0 in PH[a]:
                phase = p0
                x = peak = floor
                for i in range(4096):
                    top = max(floor, x)
                    z = top-(top-i+c-1-phase) % 7
                    if not 0 <= z < len(exact):
                        raise ArithmeticError((a, c, i, z))
                    x = exact[z] + c - digits(i)
                    peak = max(peak, x)
                    phase = 2*phase % 7
                if (x, peak) != high(c, p0, floor, 4096):
                    raise ArithmeticError((a, c, p0, x, peak))
                end_cap, peak_cap = (133, 1200) if c < a else (4095, 8191)
                if x > end_cap or peak > peak_cap:
                    raise ArithmeticError((a, c, p0, x, peak))
                print(a, c, p0, x, peak)


if __name__ == "__main__":
    verify()
