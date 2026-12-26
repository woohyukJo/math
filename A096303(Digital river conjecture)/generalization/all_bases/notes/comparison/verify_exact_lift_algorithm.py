"""Exact unit-clock word transfers and finite tests for ExactLiftAlgorithm.md.

The unrestricted solver requires no hypothesis. The clipped solver always
computes its stated strip test. To identify the resulting triples with T_h,
use the certified parameters in critical_passages(), as explained in the note.
"""

from collections import Counter
from dataclasses import dataclass


def digits(x, b):
    assert x >= 0
    result = 0
    while x:
        x, d = divmod(x, b)
        result += d
    return result


def valuation(x, b):
    assert x > 0
    result = 0
    while x % b == 0:
        x //= b
        result += 1
    return result


def ceil_log(x, b):
    k, power = 0, 1
    while power < x:
        power *= b
        k += 1
    return k


def odd_part(d):
    while d % 2 == 0:
        d //= 2
    return d


@dataclass(frozen=True)
class Exit:
    kind: str  # "hit", "lost", "end", or either edge of a test strip
    clock: int
    height: int


class ExactWords:
    """All exact first exits for fixed (base, coefficient, height, deadline)."""

    def __init__(self, b, a, h, deadline):
        assert b >= 2 and h >= 1 and deadline >= 1
        self.b, self.a, self.h = b, a, h
        self.L, self.B = b**h, deadline
        self.I = (b - 1) * max(h, ceil_log(deadline, b)) + abs(a) + 1
        self.R = b ** ceil_log(2 * self.I + 1, b)
        self.table = {}
        self.shared = 0

    def _status(self, t, x):
        if x < 0:
            return "lost"
        if x >= self.L:
            return "hit"
        return "end"

    def _step(self, t, x):
        y = x + digits(x, self.b) + self.a - digits(t, self.b)
        return Exit(self._status(t + 1, y), t + 1, y)

    def _key(self, t, x, width):
        b, I = self.b, self.I
        y, z = divmod(x, width)
        cost = digits(t // width, b)
        if y < I or y + I >= self.L // width:
            return (width, z, "edge", y, cost)
        q, r = divmod(y - I, self.R)
        return (width, z, "inside", r, digits(q, b) - cost, digits(q + 1, b) - cost)

    def _leaf(self, width):
        return width == 1

    def _word(self, t, x, width):
        assert t % width == 0 and t + width <= self.B and 0 <= x < self.L
        key = self._key(t, x, width)
        if key in self.table:
            self.shared += 1
            kind, elapsed, gain = self.table[key]
            return Exit(kind, t + elapsed, x + gain)
        result = Exit("end", t, x)
        if self._leaf(width):
            for _ in range(width):
                result = self._step(result.clock, result.height)
                if result.kind != "end":
                    break
        else:
            for _ in range(self.b):
                result = self._word(result.clock, result.height, width // self.b)
                if result.kind != "end":
                    break
        self.table[key] = (result.kind, result.clock - t, result.height - x)
        return result

    def _sizes(self):
        return 1, self.L

    def run(self, t, x):
        assert 0 <= t <= self.B and 0 <= x < self.L
        low, high = self._sizes()
        result = Exit(self._status(t, x), t, x)
        while result.kind == "end" and result.clock < self.B:
            t, x = result.clock, result.height
            if t % low or t + low > self.B:
                result = self._step(t, x)
                continue
            width = low
            while (width * self.b <= high and t % (width * self.b) == 0
                   and t + width * self.b <= self.B):
                width *= self.b
            result = self._word(t, x, width)
        return result

    def census(self, t=0, phases=None, modulus=None):
        """Counts and first failure at a fixed starting clock, no approximation."""
        M = modulus or (self.b - 1)
        allowed = None if phases is None else {p * pow(2, t, M) % M for p in phases}
        totals, first = Counter(), None
        for x in range(self.L):
            if allowed is not None and (x - t + self.a - 1) % M not in allowed:
                continue
            outcome = self.run(t, x)
            totals[outcome.kind] += 1
            if first is None and outcome.kind != "hit":
                first = (x, outcome)
        return totals, first


class LineWords(ExactWords):
    """Also stop if an interior state leaves |x - b^v t| <= radius."""

    def __init__(self, b, a, h, v, radius):
        assert h >= v and radius >= 1
        super().__init__(b, a, h, b ** (h - v))
        self.v, self.radius = v, radius
        self.numer = b ** max(v, 0)
        self.denom = b ** max(-v, 0)
        k = max(v, ceil_log(radius + self.I + 1, b))
        self.minimum = b ** (k - v)

    def _status(self, t, x):
        status = super()._status(t, x)
        if status != "end":
            return status
        delta = self.denom * x - self.numer * t
        if delta < -self.denom * self.radius:
            return "below"
        if delta > self.denom * self.radius:
            return "above"
        return "end"

    def _sizes(self):
        return self.minimum, self.B

    def _leaf(self, width):
        return width == self.minimum

    def _key(self, t, x, width):
        j = t // width
        W = self.numer * width // self.denom
        assert W > self.radius + self.I
        z = x - j * W
        assert abs(z) <= self.radius
        lo = None if j == 0 else valuation(j, self.b)
        hi = None if t + width == self.B else valuation(j + 1, self.b)
        return (width, z, lo, hi)


def strip_triples(words, H, M, phases):
    """Union over all initial clocks and heights, for the specified strip."""
    B, a, L = words.B, words.a, words.L
    high_clock = min(B, (H + words.radius) * words.denom // words.numer)
    active, triples = set(), set()
    last = min(B, high_clock + 1)
    for t in range(last):
        allowed = {p * pow(2, t, M) % M for p in phases}
        for x in range(min(H + 1, L)):
            if (x - t + a - 1) % M in allowed:
                kind = words._status(t, x)
                if kind == "above":
                    return None
                if kind == "end":
                    active.add(x)
        nxt = set()
        for x in active:
            result = words._step(t, x)
            if result.kind == "above":
                return None
            if result.kind == "hit":
                tag = (x - t + a - 1) * pow(2, B - t, M) % M
                triples.add((tag, B - result.clock, result.height - L))
            elif result.kind == "end":
                nxt.add(result.height)
        active = nxt
    for x in active:
        result = words.run(last, x)
        if result.kind == "above":
            return None
        if result.kind == "hit":
            tag = (x - last + a - 1) * pow(2, B - last, M) % M
            triples.add((tag, B - result.clock, result.height - L))
    return triples


def critical_passages(b, a, v, h, M, phases, r0, s0, H=None):
    """Compute T_h, given the certificates specified in ExactLiftAlgorithm.md.

    The caller supplies certified critical parameters. Small h below the
    eventual cutoff may be expensive. The procedure checks no certificate.
    """
    assert M in (b - 1, odd_part(b - 1))
    assert r0 >= s0 >= 1 and h >= v
    phases = set(phases)
    assert phases and {p * pow(2, b**s0, M) % M for p in phases} == phases
    H = h**12 if H is None else H
    assert H < b**h
    I = (b - 1) * h + abs(a) + 2
    d = max(r0, ceil_log(I, b))
    J, Z = b ** (13 * d), 2 * b ** (6 * d)
    k = max(v + s0, ceil_log(1 + H + I * (J + 1) + Z, b))
    radius = 2 * b ** min(k, h)
    while True:
        words = LineWords(b, a, h, v, radius)
        result = strip_triples(words, H, M, phases)
        if result is not None:
            return result
        radius *= 2


def direct(words, t, x):
    """Uncached trajectory, also usable with the optional strip."""
    kind = words._status(t, x)
    while kind == "end" and t < words.B:
        x += digits(x, words.b) + words.a - digits(t, words.b)
        t += 1
        kind = words._status(t, x)
    return Exit(kind, t, x)


def check():
    ordinary, clipped, hits, shared, memberships = 0, 0, 0, 0, 0
    for b in range(3, 12):
        h = 4 if b < 5 else 3
        P = b**h
        for a in (-2, 1, b // 2 + 2):
            for B in (P // b, P, b * P):
                words = ExactWords(b, a, h, B)
                for t in (0, 1, B // 5, B - 1):
                    for x in range(0, P, max(1, P // 16)):
                        answer = words.run(t, x)
                        assert answer == direct(words, t, x), (b, h, a, t, x)
                        ordinary += 1
                        hits += answer.kind == "hit"
                shared += words.shared
            for v in (-1, 0, 1):
                for radius in (2 * b, P // b + 1):
                    strip = LineWords(b, a, h, v, radius)
                    for t in (0, 1, strip.B // 3, strip.B - 1):
                        center = t * strip.numer // strip.denom
                        for x in (0, center // 2, center, min(P - 1, center + b)):
                            answer = strip.run(t, x)
                            assert answer == direct(strip, t, x), (b, a, h, v, t, x)
                            clipped += 1
                    shared += strip.shared
        # Test the complete set of triples with a full strip and no certificate.
        h = 2
        for v in (0, 1):
            for M in {odd_part(b - 1), b - 1}:
                phases = set(range(0, M, M // odd_part(b - 1)))
                words = LineWords(b, 2, h, v, b**h)
                H = b + 2
                expected = set()
                for t in range(words.B):
                    for x in range(H + 1):
                        tag = (x - t + words.a - 1) % M
                        if tag not in phases:
                            continue
                        out = direct(words, t, x)
                        if out.kind == "hit":
                            xi = tag * pow(2, words.B - t, M) % M
                            expected.add((xi, words.B - out.clock, out.height - words.L))
                assert strip_triples(words, H, M, phases) == expected
                memberships += len(expected)
    strip_tests = 0
    for b in range(3, 8):
        h = 5 if b <= 4 else 4
        for v in (-1, 0, 1):
            for a in (-1, 1, 3):
                words = LineWords(b, a, h, v, 2 * b + 3)
                M = odd_part(b - 1)
                phases = set(range(M))
                H = b + 1
                expected = set()
                overflow = False
                for t in range(min(words.B, (H + words.radius) *
                                   words.denom // words.numer + 1)):
                    for x in range(H + 1):
                        out = direct(words, t, x)
                        if out.kind == "above":
                            overflow = True
                        if out.kind == "hit":
                            xi = (x - t + a - 1) * pow(2, words.B - t, M) % M
                            expected.add((xi, words.B - out.clock, out.height - words.L))
                result = strip_triples(words, H, M, phases)
                assert result == (None if overflow else expected)
                strip_tests += 1
    assert hits and shared and memberships
    print("Unrestricted trajectories", ordinary, "hits", hits)
    print("Strip trajectories", clipped, "shared word evaluations", shared)
    print("Exact triple memberships in small tests", memberships)
    print("Aggregated strip tests", strip_tests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
