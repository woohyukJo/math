"""Check the local identities and explicit collisions in RecurringPassages.

Synthetic records need not be possible first passages of an actual orbit.
No exit hypothesis or assertion of recurrence is inferred from the tests.
"""

from collections import Counter
from random import Random

from verify_single_drift import digits as s


def cut_sum(b, n, x):
    return s(b, x) if x >= 0 else (b - 1) * n - 1 - s(b, -1 - x)


def cut_checks(b, rng, tally):
    D = b - 1
    for n in range(1, 7):
        B = b**n
        C = b**(n + 3) - B
        for _ in range(100):
            A = rng.randrange(-b, b + 1)
            u, z = (rng.randrange(-B, B) for _ in range(2))
            nxt = z + cut_sum(b, n, z) + A - cut_sum(b, n, u)
            assert C + nxt == C + z + s(b, C + z) + A - s(b, C + u)
            assert (nxt - u - 1 + A - 1 - 2 * (z - u + A - 1)) % D == 0
            tally["translated steps"] += 1
    # Traverse complete small intervals, stopping at the first upper hit.
    for n in (1, 2):
        B = b**n
        for A in range(-2, 4):
            for z in range(-min(B, 6), min(B, 6)):
                tag, u = (z + A - 1) % D, 0
                while u < B and -B <= z < B:
                    z += cut_sum(b, n, z) + A - s(b, u)
                    u += 1
                if z < -B:
                    continue
                tag2 = pow(2, B - u, D) * (z - u + A - 1)
                assert (tag2 - pow(2, B, D) * tag) % D == 0
                tally["end tags"] += 1


# A pair (0,e) denotes [e]. Otherwise it denotes (tau,w).
def start(record):
    tau, w = record
    return (-tau, w) if tau else (0, -1 - w)


def forward(b, H, A, rec, stop):
    n, rem = divmod(H, b - 1)
    assert not rem
    u, z = start(rec)
    while u < stop:
        assert max(abs(z), abs(u)).bit_length() < n
        z += cut_sum(b, n, z) + A - cut_sum(b, n, u)
        u += 1
    return z


def equal_leads(b, A, tau, w, tally):
    D = b - 1
    left, right = (tau, w), (tau, w + D)
    stop = 1 - tau
    constants = []
    for rec in (left, right):
        z = forward(b, 300 * D, A, rec, stop)
        constants.append((-1 - z if tau else z) - 300 * D)
    c, d = sorted(constants)
    g = d - c
    assert g % D == 0
    if not g:
        tally["immediate equality"] += 1
        return
    q, rem = divmod(g + 1 + s(b, g - 1), D)
    assert not rem and b**q > g
    L = 100 * D + (c + g - 1) % D
    H = L * b**(q + 1) + b**q - g - c
    assert forward(b, H, A, left, stop + 1) == forward(b, H, A, right, stop + 1)
    tally["same lead" if tau else "two offsets"] += 1


def different_leads(b, A, tau1, tau2, tag, tally):
    D, m = b - 1, b - 1
    while m % 2 == 0:
        m //= 2

    def record(tau):
        if tau == 0:
            return (0, (A - 2 - tag) % D)
        residue = pow(2, -tau, m) * (tag // (D // m)) % m * (D // m)
        return (tau, (residue - tau - A + 1) % D)

    left, right = record(tau1), record(tau2)
    M = 40 * D
    U = (tau1 + tau2) * M // 2 if tau2 else M // 2
    J = (b**M - 1) // D

    def splits(k):
        L = J * b**k
        return L - forward(b, L + U, A, left, 2), forward(b, L + U, A, right, 2) - L

    f, j = splits(15)
    assert min(f, j) > 0 and (f + j) % D == 0
    k, rem = divmod(1 + f + s(b, f - 1) + j + s(b, j), D)
    assert not rem and splits(k) == (f, j)
    H = J * b**k + U
    assert forward(b, H, A, left, 3) == forward(b, H, A, right, 3)
    tally["unequal leads" if tau2 else "mixed"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(381)
    counts = Counter()
    for base in range(4, 23):
        cut_checks(base, rng, counts)
        stable = (base - 1) & -(base - 1)
        for a in (-2, 1, 3):
            for lead in range(5):
                for val in range(2 * base):
                    equal_leads(base, a, lead, val, counts)
            for lead1, lead2 in ((1, 0), (3, 0), (2, 1), (4, 3)):
                different_leads(base, a, lead1, lead2, stable % (base - 1), counts)
    print(dict(counts))
