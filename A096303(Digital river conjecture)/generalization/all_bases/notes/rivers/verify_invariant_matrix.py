"""Finite first-exit colors for InvariantMatrix. No external packages.

Use deliberately short blocks and drifts proportional to their width to
produce more than one color in some labels. These are finite examples,
not counterexamples or asymptotic estimates.
"""
from array import array
from collections import Counter, defaultdict


def require(ok, *why):
    if not ok:
        raise AssertionError(why)


def modular_rank(rows, prime):
    basis = {}
    for row in rows:
        v = [z % prime for z in row]
        for col in sorted(basis):
            if v[col]:
                a = v[col]
                v = [(x - a*y) % prime for x, y in zip(v, basis[col])]
        if any(v):
            c = next(k for k, x in enumerate(v) if x)
            inv = pow(v[c], -1, prime)
            basis[c] = [(x*inv) % prime for x in v]
    return len(basis)


def experiment(b, h):
    D = b - 1
    m = D // (D & -D)
    Q = b**h
    e = Q // 5
    # Choose B from the actual worst step and witness threshold.
    B = 2*(e+D*h) + 3*m + D*h + 1
    require(B+m < Q and e+2*D*h < B, b, h)
    digit = [0]*Q
    for y in range(1, Q):
        digit[y] = digit[y//b] + y % b
    color = array('i', [0]) * (Q*Q)
    for x in range(Q*Q-1, -1, -1):
        y = x + e + digit[x//Q] + digit[x % Q]
        color[x] = color[y] if y < Q*Q else y

    labels = {}
    for j in range(m):
        v = j
        while v not in labels:
            labels[v] = j
            v = (v*2) % m
    groups = defaultdict(set)
    for x in range(Q):
        groups[labels[(x+e) % m]].add(color[x])
    split = {c: cols for c, cols in groups.items() if len(cols) >= 2}
    if not split:
        return 0

    prefixes = [Q//b]
    for j in range(D*(h-1)):
        prefixes.append(prefixes[-1] + b**(j//D))
    rising = [v for v in range(B) if m + digit[v+m] > digit[v]]
    rows, diff, support = [], [], Counter()
    for j, u in enumerate(prefixes, 1):
        require(digit[u] == j and Q//b <= u < Q)
        row = color[u*Q:u*Q+B+m]
        for a, cols in split.items():
            require(cols <= {row[v] for v in range(B) if labels[(v+e+j) % m] == a})
            require(any(row[v+m] != row[v] and labels[(v+e+j) % m] == a for v in rising))
        rows.append(row)
        delta = [row[v+m]-row[v] for v in rising]
        diff.append(delta)
        support.update(i for i, val in enumerate(delta) if val)
    max_support = max(support.values())
    rank, original = (modular_rank(M, 1000000007) for M in (diff, rows))
    require(len(rows) <= max_support * rank and rank <= original)
    print(f"base={b}, h={h}, e={e}, split labels={len(split)}, "
          f"rows={len(rows)}, max support={max_support}, ranks={rank}/{original}")
    return len(rows)


if __name__ == '__main__':
    tested = sum(experiment(b, h) for b,h in
                 ((5, 4), (6, 3), (7, 3), (10, 3), (11, 3), (12, 3)))
    require(tested)
    print("Rows with multiple first-exit colors on a label:", tested)
