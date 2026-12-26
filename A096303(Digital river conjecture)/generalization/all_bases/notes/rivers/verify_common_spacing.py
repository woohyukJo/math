"""Small finite runs for CommonSpacing. The chosen dimensions serve
only to exercise the reduction, lifting and spacing checks.
"""
from itertools import combinations

from exit_oracle import exit_vector
from verify_individual_words import must, s


def trial(b, d0, k0, options, clocks):
    D = b-1
    m = D // (D & -D)
    d, k = d0, k0
    table = exit_vector(b, d0, k0)
    roots = set(table)
    sizes = [len(roots)]
    while True:
        nextrows = []
        for t in range(1, options+1):
            nd = d + 1 - D*t
            must(nd > 0, b, d)
            nf = exit_vector(b, nd, k+t)
            new = {nf[x] for x in roots}
            nextrows.append((len(new), t, nd, nf, new))
        size, t, nd, nf, new = min(nextrows)
        if size == len(roots):
            break
        d, k, roots = nd, k+t, new
        sizes.append(size)

    entries = sorted(roots)
    images = [x+s(b, x) for x in entries]
    pairs = [(i,j) for i,j in combinations(range(len(entries)), 2)
             if (entries[i]-entries[j]) % m == 0]
    gap = min((abs(images[i]-images[j]) for i,j in pairs), default=None)
    must(gap != 0)
    history = []
    for _, t, drift, nf, new in nextrows:
        P = b**(k+t)
        paths = []
        for x in entries:
            path = [x]
            for i in range(clocks+4):
                path.append(path[-1]+drift+s(b, path[-1]))
            must(path[-1] < P)
            paths.append(path)
        for i,j in combinations(range(len(entries)), 2):
            must(not set(paths[i]).intersection(paths[j]), "injection")
        compare = min((abs(paths[i][u]-paths[j][v])
                       for i,j in combinations(range(len(entries)), 2)
                       for u in range(1, clocks+1)
                       for v in range(clocks+5)
                       if (paths[i][u]-paths[j][v]) % m == 0), default=None)
        history.append((t, compare))
    if pairs:
        # Verify the final options by forward iteration without the oracle.
        for _, t, drift, nf, _ in nextrows:
            P = b**(k+t)
            for x in entries:
                z = x
                while z < P:
                    z += drift+s(b, z)
                must(z-P == nf[x])
    print(b, d0, "sizes", sizes, "same-phase pairs", len(pairs),
          "first gap", gap, "steps and minimum gaps", history)
    return len(pairs)


if __name__ == "__main__":
    counts = [trial(b, d, k, 3, 3)
              for b,d,k in ((2, 144, 10), (4, 150, 5), (6, 150, 4),
                            (8, 200, 4), (10, 250, 4), (12, 328, 3))]
    # These shorter lists of options leave nontrivial survivors. The other
    # models eliminate all equal-phase pairs already at the finite cuts.
    counts += [trial(2, 325, 11, 2, 3), trial(2, 147, 10, 1, 3),
               trial(5, 288, 5, 1, 3)]
    must(sum(counts) > 0)
