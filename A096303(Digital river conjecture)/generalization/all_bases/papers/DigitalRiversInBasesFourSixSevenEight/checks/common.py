"""Generic finite checks of Sections 2-6 of DigitalRiversInBasesFourSixSevenEight.tex, for any base b.

Every function either enumerates all states of a finite system or propagates
a rigorous bound. Standard library only. Run with assertions enabled.
"""
from functools import lru_cache
from fractions import Fraction

if not __debug__:
    raise SystemExit("Enable assertions")


@lru_cache(maxsize=None)
def digit_table(b, n):
    s = [0]*n
    for x in range(1, n):
        s[x] = s[x//b] + x % b
    return s


def ds(b, x):
    """digit sum of a nonnegative integer"""
    assert x >= 0
    a = 0
    while x:
        x, d = divmod(x, b)
        a += d
    return a


@lru_cache(maxsize=None)
def prefix_max(b, n):
    """G[v] = max_{0<=y<=v} F(y)"""
    s = digit_table(b, n)
    G, m = [0]*n, 0
    for y in range(n):
        m = max(m, y+s[y])
        G[y] = m
    return G


@lru_cache(maxsize=None)
def residue_max(b, n):
    """Gr[r][v] = max F(y) over y<=v, y = r mod D (or -1)"""
    D = b-1
    s = digit_table(b, n)
    out = []
    for r in range(D):
        row, top = [], -1
        for y in range(n):
            if y % D == r:
                top = max(top, y+s[y])
            row.append(top)
        out.append(row)
    return out


# ------------------------------------------------------------ reverse words
def reverse_word(b, c, floor, V, length, entry=None):
    """Read one decreasing word: v -> max(floor, entry(j), G[v]+c-s(j)).
    Returns True if the value never exceeds V and ends at most V."""
    s = digit_table(b, length)
    G = prefix_max(b, V+1)
    v = V
    for j in range(length-1, -1, -1):
        v = max(floor, G[v]+c-s[j])
        if entry is not None:
            v = max(v, entry(j))
        if v > V:
            return False
    return True


def least_ceiling(b, c, floor, length, entry=None, top=None):
    """least V such that the word started at V never exceeds V. The process
    is monotone in its start (G is a prefix maximum), so we iterate the
    maximum attained until it is stable."""
    s = digit_table(b, length)
    V = max(floor, 0, max(entry(j) for j in range(length)) if entry else 0)
    top = top or 100*max(V, 10)
    while True:
        G = prefix_max(b, top+1)
        v, peak = V, V
        for j in range(length-1, -1, -1):
            v = max(floor, G[v]+c-s[j])
            if entry is not None:
                v = max(v, entry(j))
            peak = max(peak, v)
            assert peak <= top, (b, c, floor, peak)
        if peak == V:
            assert reverse_word(b, c, floor, V, length, entry)
            return V
        V = peak


# ------------------------------------------------------------ return data
def reverse_bound(b, c, X):
    """an upper bound for R_c(X): fixed point of one decreasing word of
    length b^5 with restarts X; higher words have a positive prefix."""
    return least_ceiling(b, c, 0, b**5, entry=lambda j: X)


def digits_of(b, x):
    out = []
    while x:
        x, d = divmod(x, b)
        out.append(d)
    return out or [0]


def recover(b, c, m, V, nmax):
    """least n such that every deficit r <= V at the boundary becomes negative
    within n steps of r -> F(r) - D*m + 1 - c + s(u), u = 0, 1, ..."""
    D = b-1
    if V < 5000:
        G = prefix_max(b, 5001)
        r, n = V, 0
        while r >= 0:
            r = G[r]-D*m+1-c+ds(b, n)
            n += 1
            assert n <= nmax, (b, c, m, V)
        return n
    # digit sums below V are at most D*len(V), clock digit sums at most D*len(nmax)
    drop = D*m-1+c-D*len(digits_of(b, V))-D*len(digits_of(b, nmax))
    assert drop > 0
    n = V//drop+1
    assert n <= nmax, (b, c, m, V)
    return n


def small_return(b, c, m):
    """exact return data at a small order m (Section 4)"""
    D = b-1
    k = min(m, 5)
    s = digit_table(b, b**k)
    V = least_ceiling(b, -c, 0, b**k, entry=lambda j: D*m-2-c-s[j], top=60*D*m)
    assert V < b**m, (b, c, m, V)
    return V, recover(b, c, m, V, b*b)


def large_return(b, c, m0, kmax, nmax):
    """Lemma (large orders) for all m >= m0: with k the length of D*m, the
    deficits stay at most V_k = b^k + R_{1-c}(Dk) < b^m and are recovered
    within nmax steps. For k > kmax, R_0(Dk) <= 2(bDk)^4 by Lemma poly(a)."""
    D = b-1
    assert c >= 1
    worst = 0
    for k in range(len(digits_of(b, D*m0)), kmax+1):
        mlo = max(m0, -(-b**(k-1)//D))
        if D*mlo >= b**k:
            continue
        V = b**k+reverse_bound(b, 1-c, D*k)
        assert len(digits_of(b, V)) <= mlo, (b, k)   # V < b^mlo
        worst = max(worst, recover(b, c, mlo, V, nmax))
    for k in range(kmax+1, 401):
        # V <= b^k + 2(bDk)^4 and D*m >= b^(k-1): nmax steps of drop
        # D*m - 1 - D(k+2) - D*2 suffice
        assert D*k > R0LIMIT[b]
        assert b**k+2*(b*D*k)**4 < nmax*(b**(k-1)-1-D*(k+4))
    return worst


R0LIMIT = {6: 216, 7: 343, 8: 512}   # X_0 of Lemma poly


def return_table(b, c, m0, kmax=80):
    rows = {m: small_return(b, c, m) for m in range(2, m0)}
    return rows, large_return(b, c, m0, kmax, b+3)


# ------------------------------------------------------------ local ascent
def local_run(b, c, m, t, z, A):
    """Local rule of order m from (t,z); returns the final local clock.
    Asserts the conditions of 'good at order m'."""
    D = b-1
    while z < A:
        assert t < A, ("too slow", b, c, m, t, z)
        if z >= 0:
            z = z + ds(b, z) + c - ds(b, t)
        else:
            assert m >= 2, ("negative at the origin", b, c, t, z)
            z = z + D*m - 1 - ds(b, -1-z) + c - ds(b, t)
            assert z >= 0, ("dip not repaired", b, c, m, t, z)
        t += 1
    return t


def ok(phases, t, q):
    """phases is a set of phases, or a predicate on (local clock, phase)"""
    return phases(t, q) if callable(phases) else q in phases


def signed_run(b, c, m, t, z, A, final):
    """Local rule of order m from (t,z) until z >= A. Asserts t < A and
    z > -b^m; if final, every dip must land at A or above."""
    D = b-1
    dips = 0
    while z < A:
        assert t < A, ("too slow", b, c, m, t, z)
        assert z > -b**m, ("too low", b, c, m, t, z)
        if z >= 0:
            z = z+ds(b, z)+c-ds(b, t)
        else:
            assert m >= 2
            dips += 1
            z = z+D*m-1-ds(b, -1-z)+c-ds(b, t)
            assert not final or z >= A, ("dip", b, c, m, t, z)
        t += 1
    return dips


def lower_data(b, c, phases, starts, m0=12):
    """Hypotheses of the aligned ascent theorem.
    (i)   Sigma_0: runs of order 0 from the states starts(t,z);
    (ii)  2 <= m < m0: runs of order m from (0,z), -1-V_m <= z < A;
    (iii) m >= m0: runs of order m0 from (t,z), t <= n_big, 0 <= z < A,
          with every dip landing at A or above (this covers all m >= m0).
    Returns (table, n_big, number of runs, number of dips)."""
    D, A = b-1, b*b
    rows, nbig = return_table(b, c, m0)
    runs = dips = 0
    for t0 in range(A):
        for z0 in range(A):
            if ok(phases, t0, (t0+1-c-z0) % D) and starts(t0, z0):
                assert signed_run(b, c, 0, t0, z0, A, False) == 0
                runs += 1
    for m in range(2, m0):
        for z0 in range(-1-rows[m][0], A):
            if ok(phases, 0, (1-c-z0) % D):
                dips += signed_run(b, c, m, 0, z0, A, False)
                runs += 1
    for t0 in range(nbig+1):
        for z0 in range(A):
            if ok(phases, t0, (t0+1-c-z0) % D):
                dips += signed_run(b, c, m0, t0, z0, A, True)
                runs += 1
    return rows, nbig, runs, dips


# ------------------------------------------------------------ words
def word_scan(b, c, phase0, entry, length, limit):
    """Envelope: greatest height through one word with entries <= entry
    at every clock. phase0 is the phase at clock 0. Returns (peak, end)."""
    D = b-1
    Gr = residue_max(b, limit)
    s = digit_table(b, length)
    v, peak, q = -1, 0, phase0
    for t in range(length):
        cap = max(v, entry)
        assert cap < limit
        r = (t+1-c-q) % D
        top = Gr[r][cap]
        v = top+c-s[t] if top >= 0 else -1
        peak = max(peak, v)
        q = 2*q % D
    return peak, v


def words_condition(b, c0, E0, V0, n0):
    D = b-1
    assert D >= c0+3 and D*19+c0 <= E0 and V0 <= b**7
    for p in range(3, 16):
        assert b**p+(D*(p+4)+c0)*b**n0 < b**(p+4)
    for p in range(16, 201):
        p1 = (p-7)//3
        n1 = 2*p1+10
        assert D*(p+4)+c0 <= b**p1 and b**p+(D*(p+4)+c0)*b**n1 < b**(p+4)
        assert 2*b**(p1+4) <= b**(p+4)
