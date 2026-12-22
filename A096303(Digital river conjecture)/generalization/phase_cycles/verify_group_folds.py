"""Reproduce grouped digit-sum folds with one translation per step.

Run with Python 3 and no dependencies. For each case we first fix a
single list of b translations, then use it on every candidate. The
filter checks all candidates by interval bounds. For the deliberately
rejected inputs and a sample of survivors it also computes every orbit.
"""

from functools import lru_cache


def check(ok, *context):
    if not ok:
        raise AssertionError(context)


def digit_sum(b, x):
    check(x >= 0, b, x)
    total = 0
    while x:
        x, d = divmod(x, b)
        total += d
    return total


class Group:
    def __init__(self, b, z, W, cap):
        self.b = b
        self.W = W
        D = b - 1
        r = self.r = min(W // (2 * D), cap)
        self.count = 4**b + 1
        self.spacing = D * b**(r + 1)
        # The translation from [z,z+W] is a multiple of D. Since
        # b == 1 mod D, one small leading multiplier always suffices.
        lead = (z - 1 + W // 2) % D
        self.first = lead * b**(r + 1) + b**r - W // 2
        check(self.first >= z and (self.first - z) % D == 0, b, r, z)
        check((self.first + W // 2) % b**(r + 1) == b**r, b, r)

        # C depends only on b. Reserve room on both sides of the
        # selected boundary for the entire lattice of candidates.
        C = 1
        while b**(C - 1) < 4 * D * (self.count + 1):
            C += 1
        self.C = C
        self.block = b**(r + C)
        self.max_charge = D * (r + C + 1)
        self.diameter = W + b * self.max_charge
        check(b**r > self.diameter, b, r, "carry too small for the group")
        check(self.diameter < self.spacing, b, r, "overlapping envelopes")
        check(self.first + (self.count - 1) * self.spacing + W < self.block,
              b, r, "initial block")

        # Exact sums for small suffixes, caching only high prefixes.
        self.unit = b
        while self.unit <= self.diameter:
            self.unit *= b
        self.digits = [0] * self.unit
        for x in range(1, self.unit):
            self.digits[x] = self.digits[x // b] + x % b
        self.high_sum = lru_cache(maxsize=512)(lambda x: digit_sum(b, x))

    def origin(self, j):
        check(0 <= j < self.count, j)
        return self.first + j * self.spacing

    def F(self, x):
        hi, lo = divmod(x, self.unit)
        return x + self.digits[lo] + self.high_sum(hi)

    def images(self, j, shifts):
        """Full images of all W+1 inputs of candidate j at each stage."""
        x = self.origin(j)
        values = list(range(x, x + self.W + 1))
        yield values
        for shift in shifts:
            values = [self.F(v) + shift for v in values]
            check(min(values) >= 0, self.b, j, "negative image")
            yield values

    def translations(self, targets):
        """Place the low end of one selected candidate across each seam."""
        shifts = []
        for t, j in enumerate(targets, 1):
            for values in self.images(j, shifts):
                pass
            raw = [self.F(v) for v in values]
            check(min(raw) < max(raw), self.b, j, "singleton target")
            shifts.append(t * self.block - min(raw) - 1)
        # The last addition cannot change the output diameter.
        shifts.append(self.b + 7)
        return shifts

    def all_candidates(self, shifts, targets):
        """Certify the full survivor count without allocating 4**b sets."""
        check(len(shifts) == self.b and len(set(targets)) == self.b - 1)
        rejected = set()
        total = 0
        for t, j in enumerate(targets, 1):
            total += shifts[t - 1]
            seam = t * self.block
            # At step t all images from candidate k lie in
            # [origin(k)+total, origin(k)+total+span]. This follows
            # inductively from the digit bound for inputs < b*block.
            span = self.W + t * self.max_charge
            lo = self.first + total
            hi = self.origin(self.count - 1) + total + span
            check((t - 1) * self.block <= lo <= hi < (t + 1) * self.block,
                  self.b, t, "range of enclosing blocks")
            start = self.origin(j) + total
            check(start < seam <= start + span, self.b, t, "missing seam")
            # The endpoints are affine in k. These two inequalities
            # certify every k<j and every k>j, respectively.
            check(start + span - self.spacing < seam <= start + self.spacing,
                  self.b, t, "second candidate at seam")
            # Verify the straddling with the exact set rather than
            # relying on a possibly too wide interval.
            for u, values in enumerate(self.images(j, shifts[:t])):
                crossed = min(values) // self.block != max(values) // self.block
                check(crossed == (u == t), self.b, j, u, "unexpected rejection")
            check(min(values) == seam - 1 <= max(values) - 1, self.b, t)
            rejected.add(j)
        return rejected

    def width_bounds(self):
        """Upper bounds for every survivor using just its enclosing interval.

        For an input interval shorter than b**p there is at most one
        internal multiple M of b**p. To its left use
        F(M-u)-F(M) = D*ord_b(M)-1-u-s_b(u-1).
        To its right use F(M+v)-F(M) = v+s_b(v).
        Initially ord_b(M)=r and the seam is central. On later steps
        ord_b(M)<r+C for each survivor. In a single b**p-block only
        the last p digits vary. The final excess over W-D*r is at
        most D*C + b*(1+2*D*p), with p=O_b(log W).
        """
        p, unit = 0, 1
        while unit < self.unit:
            unit *= self.b
            p += 1
        D = self.b - 1
        check(unit == self.unit and p <= self.r and self.diameter < unit)
        base = self.W - D * self.r
        error = 1 + 2 * D * p
        bounds = [self.W, base + error]
        for _ in range(1, self.b):
            bounds.append(max(bounds[-1], D * (self.r + self.C - 1)) + error)
        check(bounds[-1] <= base + D * self.C + self.b * error)
        return bounds

    def sample(self, shifts, rejected):
        candidates = {0, self.count // 2, self.count - 1}
        candidates.update(j + side for j in rejected for side in (-1, 1))
        if self.count <= 100:
            candidates.update(range(self.count))
        candidates.difference_update(rejected)
        check(candidates, self.b, "empty sample")
        widths = []
        bounds = self.width_bounds()
        for j in sorted(candidates):
            for t, values in enumerate(self.images(j, shifts)):
                lo, hi = min(values), max(values)
                if t < self.b:
                    check(lo // self.block == hi // self.block, self.b, j, t)
                check(hi - lo <= bounds[t], self.b, j, t, "width")
            widths.append(hi - lo)
        return widths, bounds[-1]


def example(b, W, cap):
    group = Group(b, 137, W, cap)
    # Each selected candidate has two neighbors and the indices are
    # distinct. All translations are fixed before the verification.
    targets = [group.count * t // b for t in range(1, b)]
    shifts = group.translations(targets)
    rejected = group.all_candidates(shifts, targets)
    widths, bound = group.sample(shifts, rejected)
    survivors = group.count - len(rejected)
    center = W - (b - 1) * group.r
    check(survivors == group.count - b + 1 and survivors > 0)
    check(bound < W, b, W, "bound does not contract")
    check(all(abs(w - center) <= bound - center for w in widths),
          b, W, "sample deviation from the central fold")
    print(f"b={b:2} W={W} r={group.r:4} C={group.C:2} "
          f"dropped={len(rejected)} kept={survivors:7} "
          f"W-Dr={center:4} upper={bound:4} "
          f"exact[{len(widths):2}]={min(widths)}..{max(widths)}")


if __name__ == "__main__":
    for radix in range(2, 11):
        example(radix, 2400, 2400)
        example(radix, 3072, 3072 // (3 * (radix - 1)))
    print("All grouped folds passed.")
