"""Finite examples for IndividualWords and MinimalShift.

The full finite list of entrance pairs is propagated. These examples
also allow a hit later in a block. No asymptotic cutoff is tested.
"""

from collections import Counter


def must(test, *context):
    if not test:
        raise AssertionError(context)


def s(b, x):
    must(x >= 0)
    total = 0
    while x:
        x, a = divmod(x, b)
        total += a
    return total


def test(b, e, d0, k0, q, residue, word):
    D = b - 1
    incoming = {(x, i) for x in range(d0 + D * k0) for i in range(q)}
    initial = incoming.copy()
    ds, ks, tau = [d0], [k0], []
    visits = []

    def play(inbound, drift, origin, size):
        failures = set()
        tested = 0
        for x, a in inbound:
            x += origin
            recent = []
            while x < origin + size:
                recent.append(x % b)
                if len(recent) > len(word):
                    recent.pop(0)
                if tuple(recent) == word and (a + 1 - len(word)) % q == residue:
                    break
                x += s(b, x) + drift
                a += 1
                tested += 1
            else:
                failures.add((x - origin - size, a % q))
        return failures, tested

    for _ in range(5):
        if not incoming:
            break
        options = []
        for t in (1, 2, 3):
            k = ks[-1] + t
            d = ds[-1] + 1 - D * t
            if d <= e or b**k > 1500000:
                continue
            failed, _ = play(incoming, d, 0, b**k)
            options.append((len(failed), t, k, d, failed))
        must(options, b, incoming)
        _, t, k, d, failed = min(options)
        must(all(x < d + D * k for x, _ in failed))
        tau.append(t)
        ks.append(k)
        ds.append(d)
        visits.append((len(incoming), set(failed)))
        incoming = failed
    must(not incoming and tau)

    # Place the chosen sequence, then repeat with physical positions only.
    V = [(b**(ds[-1]-e) - 1) // D]
    for t in reversed(tau):
        V.append(V[-1] * b**t - 1)
    V.reverse()
    Y = [v * b**k for v, k in zip(V, ks)]
    must(all(Y[i] + b**ks[i] == Y[i+1] for i in range(len(tau))))
    must(all(s(b, v) + e == d for v, d in zip(V, ds)))

    incoming = initial
    total = 0
    for i in range(1, len(Y)):
        failed, n = play(incoming, e, Y[i], b**ks[i])
        must((len(incoming), failed) == visits[i-1])
        incoming = failed
        total += n
    must(not incoming)
    print("block model", b, "word", word, "tau", tau, "sizes", [(n, len(v)) for n, v in visits],
          "physical steps", total)
    return len(initial)


def crossings(b):
    D = b-1
    m = D // (D & -D)
    count = Counter()
    for e in (0, 2, 10*b):
        step = lambda z: z + s(b, z) + e
        for a in range(1, m+1):
            x = a
            high = step(a)
            # A first crossing skipped by all image points up to x.
            while high < 5000:
                nxt = step(x + m)
                for w in range(high, nxt, m):
                    must(step(x) <= w < nxt and (w - step(x)) % m == 0)
                    if step(x) != w:
                        must(step(x) == w-m and nxt == w+m)
                        must(w == x + s(b, x) + e + m and x % b < b-m)
                        count["forced"] += 1
                    count["crossings"] += 1
                high = max(high, nxt)
                x += m
    return count


if __name__ == "__main__":
    cases = ((2, 3, 28, 6, 2, 0, (0, 1, 1, 0)),
             (3, 1, 24, 4, 2, 1, (2, 2, 2)),
             (4, 2, 37, 3, 2, 1, (3, 2, 0)),
             (5, 0, 38, 3, 3, 2, (4, 4)))
    print("entrances", sum(test(*p) for p in cases))
    c = Counter()
    for b in range(2, 20):
        c.update(crossings(b))
    print(dict(c))
