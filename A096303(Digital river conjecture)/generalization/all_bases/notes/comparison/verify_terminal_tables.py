"""Finite terminal table calculations in the range of TerminalTables.

The guaranteed termination theorem is for sufficiently large bases and
the indicated coefficient interval. The lower cutoff on the base is not
specified. The executable examples below are only finite identity checks.
"""
from collections import Counter
from random import Random

from verify_exact_lift_algorithm import LineWords, ceil_log, digits
from verify_unit_trials import bracket, ordered_passage, rotation_orbit


def recovery_scale(b):
    k = b//((b-1).bit_length()**8)
    if k < 9:
        raise ValueError("Asymptotic mesh unavailable")
    return k


def safe_increment(b):
    L = b.bit_length()-1
    u = L*L*(L.bit_length()-1)
    exponent = 0
    while (64*(exponent+1))**3 <= u:
        exponent += 1
    return b >> exponent


def refine(b, orbit):
    k = recovery_scale(b)
    d, _ = bracket(b, orbit)
    for i in range(3):
        a, n = d+i, (3+i)*k
        H = b**4*n**12
        gamma = b**(n-8)+(a+b//5)*b**4
        if any(ordered_passage(b, n, a, p, H, gamma) for p in orbit):
            return a, n
    raise ValueError("Three trials failed. Check the base hypothesis")


def choices(b, phase):
    """All minimal orbits of one stable negative comparison cycle."""
    D = b-1
    if not 0 < phase < D or phase % (D & -D):
        raise ValueError("Expected a nonzero stable representative")
    todo, p = set(), phase
    while p not in todo:
        todo.add(p)
        p = 2*p % D
    trials = {}
    while todo:
        orbit = rotation_orbit(b, min(todo))
        trials[orbit] = refine(b, orbit)
        todo.difference_update(orbit)
    return trials


def early_interval(b, trials):
    high = max(a for a, _ in trials.values())
    step = safe_increment(b)
    return range(high+step, high+2*step+1)


def order_list(b, a, h, orbit, negative, positive, radius):
    """Signed list via translation by the power in space and time.

    Record keys consist of a deadline phase, lead and overshoot or,
    with lead -1, the missed distance less one.
    """
    P, D = b**h, b-1
    if negative > P or positive >= P:
        raise ValueError("Input interval exceeds the signed chart")
    words = LineWords(b, a, h+1, 0, radius)
    words.L = words.B = 2*P
    records = set()
    rotations = pow(2, P, D)
    for p in orbit:
        tag = rotations*p % D
        first = -negative + ((p+1-a+negative) % D)
        for x in range(first, positive+1, D):
            result = words.run(P, P+x)
            if result.kind == "hit":
                data = tag, 2*P-result.clock, result.height-2*P
            elif result.kind == "end":
                data = tag, -1, 2*P-1-result.height
            else:
                raise ArithmeticError("An input violated the promised strip")
            records.add(data)
    return frozenset(records)


def confirmed_table(b, trials, orbit, coefficient, max_height=None):
    """Return the confirmed table and its stopping order, or None at a limit.

    The input trials must be those computed by choices() for the base
    and this cycle. The stopping criterion relies on the large-base theorem.
    """
    p, n = trials[orbit]
    k = recovery_scale(b)
    if not p+2 <= coefficient <= early_interval(b, trials).stop-1:
        raise ValueError("Coefficient is outside the signed table theorem")
    D = b-1
    W = b**(n-5)+b*b
    h = 6*k
    previous = None
    while max_height is None or h <= max_height:
        U = b**ceil_log(b**(5*k+2)+h**14, b)
        table = order_list(b, coefficient, h, orbit,
                           1+10*W+4*b*D*h, h**12, 3*U)
        if {record[0] for record in table} != set(orbit):
            raise ArithmeticError("Missing deadline tag")
        if previous is not None and not table <= previous:
            raise ArithmeticError("Inclusion failed")
        if len(table) == len(orbit):
            return table, h
        previous = table
        h += 1
    return None


def direct(b, a, h, orbit, negative, positive):
    P, D = b**h, b-1
    records = set()
    for x in range(-negative, positive+1):
        p = (x+a-1) % D
        if p not in orbit:
            continue
        tag = pow(2, P, D)*p % D
        for t in range(P):
            sx = digits(x, b) if x >= 0 else D*h-1-digits(-1-x, b)
            x += sx+a-digits(t, b)
            if x < -P:
                raise ArithmeticError('Short chart exhausted')
            if x >= P:
                records.add((tag, P-t-1, x-P))
                break
        else:
            records.add((tag, -1, P-1-x))
    return records


def checks():
    stats = Counter()
    gen = Random(97)
    for b in (4, 6, 7, 8, 10, 12, 15, 16, 21, 30):
        D = b-1
        for _ in range(25):
            phase = gen.choice(list(range(D & -D, D, D & -D)))
            orbit = rotation_orbit(b, phase)
            a = gen.randint(-1, 3)
            P = b*b
            args = b, a, 2, orbit, gen.randint(1, P//2), gen.randint(1, P//2)
            # Short orders outside the theorem can leave the lower chart.
            try:
                expected = direct(*args)
            except ArithmeticError:
                try:
                    order_list(*args, 2*P)
                except ArithmeticError:
                    stats["rejected chart"] += 1
                else:
                    raise AssertionError("A lower exit was missed")
            else:
                assert order_list(*args, 2*P) == expected
                stats["direct list"] += 1
            for _ in range(20):
                x = gen.randrange(-P, P)
                t = gen.randrange(P)
                left = digits(P+x, b)-digits(P+t, b)
                right = digits(x % P, b)+x//P-digits(t, b)
                assert left == right
                stats["lifted inputs"] += 1
    for b, h, a, radius in ((4, 6, 1, 300), (6, 5, 1, 300), (10, 4, 2, 1000)):
        args = b, a, h, rotation_orbit(b, 1), 14, 14
        expected = direct(*args)
        assert LineWords(b, a, h+1, 0, radius).minimum <= b**h
        assert expected == order_list(*args, radius)
        stats["interior words"] += 1
    for b in (2**v+1 for v in range(10, 2000, 5)):
        U = safe_increment(b)
        L = b.bit_length()-1
        target = L*L*(L.bit_length()-1)
        g = (b//U).bit_length()-1
        assert (64*g)**3 <= target < (64*(g+1))**3
        stats["integer margin"] += 1
    return dict(stats)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(checks())
