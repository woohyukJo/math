"""Increasing lower bounds for the exact unit coefficient.

The theorem is asymptotic in the base. This module does not recognize the
onset and does not recognize the last update. Running the file performs
only short arithmetic checks, never an unbounded search.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import product
from random import Random

from verify_exact_lift_algorithm import LineWords, digits, ceil_log


def rotation_orbit(b, phase):
    """Minimal orbit of a nonzero stable representative modulo b-1."""
    D = b-1
    if not 0 < phase < D or phase % (D & -D):
        raise ValueError("Expected a nonzero stable representative")
    step = pow(2, b**((b-1).bit_length()+1), D)
    orbit, p = set(), phase
    while p not in orbit:
        orbit.add(p)
        p = step*p % D
    return frozenset(orbit)


def ordered_passage(b, n, a, phase, floor, allowance):
    """Any starting clock and a single maximum at each successive clock."""
    D = b-1
    if floor < D-1:
        raise ValueError("The floor must include every initial residue")
    P = b**n
    value = -1
    for t in range(P+1):
        residue = (phase+t+1-a) % D
        value = max(value, floor-(floor-residue) % D)
        if value >= P-allowance:
            return True
        if t == P:
            break
        # A lower argument cannot compensate for the discarded distance.
        value = max(y+digits(y, b) for y in range(
            value, max(-1, value-D*n-1), -D)) + a-digits(t, b)
        phase = 2*phase % D
    return False


def bracket(b, orbit):
    """FiniteUnitBracket. Exponential in the tested order."""
    k = b//((b-1).bit_length()**8)
    if k < 9:
        raise ValueError("The asymptotic mesh is not available at this radix")
    cap = b//5
    for a in range(-cap, cap+1):
        for n in range(k, 2*k+1):
            H, gap = b**4*n**12, b**(n-8)+(a+cap)*b**4
            if any(ordered_passage(b, n, a, p, H, gap) for p in orbit):
                return a, 2*k
    raise ValueError("No initial bracket. Check the large-base hypothesis")


def trial_lists(b, a, n, orbit, floor, gap, narrow, radius):
    """Union of the exact records retained inside the specified strip.

    Each entry is (tag, lead, overshoot) or (tag, -1, deficit).
    Equality with the unrestricted test uses the hypotheses of UnitTrials.
    """
    if not 0 <= narrow < gap or floor < 0:
        raise ValueError("Invalid allowances")
    D, P = b-1, b**n
    words = LineWords(b, a, n, 0, radius)
    output = set()
    top = min(P, floor+radius)
    for t in range(top+1):
        for p in orbit:
            tag = pow(2, P, D)*p % D
            low = (pow(2, t, D)*p+t+1-a) % D
            for x in range(low, min(floor+1, P), D):
                event = words.run(t, x)
                if event.kind == "hit":
                    output.add((tag, P-event.clock, event.height-P))
                elif event.kind == "end" and event.height >= P-gap:
                    output.add((tag, -1, P-1-event.height))
    short = {e for e in output if e[1] >= 0 or e[2] <= narrow}
    return frozenset(output), frozenset(short)


def exact_trial(b, a, n, orbit):
    """UnitTrials, sections 1 and 4, for an eligible order only."""
    if n < 2:
        raise ValueError("Order must be at least two")
    S = b**ceil_log(n**14, b)
    return trial_lists(b, a, n, orbit, n**12, n**8, n**5, 2*S)


@dataclass(frozen=True)
class Stage:
    order: int
    lower_bound: int
    records: object  # None while waiting or on a change, else the short list


def stages(b, phase, stop):
    """Finite list of stages through stop. Never infer stabilization."""
    orbit = rotation_orbit(b, phase)
    d, m = bracket(b, orbit)
    a = d
    for n in range(1, stop+1):
        records = None
        if m < n.bit_length() and n >= b**m:
            full, short = exact_trial(b, a, n, orbit)
            if not full:
                a = min(a+1, d+2)
                m = n
            else:
                records = short
        yield Stage(n, a, records)


def brute_lists(b, a, n, orbit, floor, gap, narrow, radius):
    """Independent stepwise enumeration at short lengths."""
    all_records = set()
    P, D = b**n, b-1
    for t, x in product(range(P+1), range(min(P, floor+1))):
        normalized = (x-t+a-1) % D
        if not any(pow(2, t, D)*p % D == normalized for p in orbit):
            continue
        tag = normalized*pow(2, P-t, D) % D
        while True:
            if x >= P:
                all_records.add((tag, P-t, x-P))
                break
            if x < 0 or abs(x-t) > radius:
                break
            if t == P:
                if x >= P-gap:
                    all_records.add((tag, -1, P-1-x))
                break
            x += digits(x, b)+a-digits(t, b)
            t += 1
    return all_records, {e for e in all_records if e[1] >= 0 or e[2] <= narrow}


def checks():
    from verify_finite_unit_bracket import phase_max
    stats = Counter()
    gen = Random(96)
    for b in (4, 6, 7, 8, 10, 11, 12, 15, 16, 21):
        D = b-1
        base_phases = list(range(D & -D, D, D & -D))
        for p in base_phases:
            orbit = rotation_orbit(b, p)
            for r in (D.bit_length()+1, D.bit_length()+3, D.bit_length()+12):
                assert {pow(2, b**r, D)*x % D for x in orbit} == orbit
                stats["rotation"] += 1
        for _ in range(8):
            phase = gen.choice(base_phases)
            a = gen.randint(-3, 5)
            h = gen.randint(b, 2*b)
            deficit = gen.randrange(1, 3*b)
            orbit = rotation_orbit(b, phase)
            radius = gen.randrange(1, 4*b)
            narrow = gen.randrange(deficit)
            args = (b, a, 2, orbit, h, deficit, narrow, radius)
            assert trial_lists(*args) == brute_lists(*args)
            stats["two lists"] += 1
            assert ordered_passage(b, 2, a, phase, h, deficit) == (
                phase_max(b, 2, a, phase, h, deficit, True) is not None)
            stats["initial maximum"] += 1
            assert trial_lists(*args[:-1], b*b) == brute_lists(*args[:-1], b*b)
            stats["whole rectangle"] += 1
    # Smaller radii and a longer horizon exercise the compressed interior.
    for b, n in ((4, 5), (6, 4), (7, 4)):
        orbit = rotation_orbit(b, (b-1) & -(b-1))
        for a in (-1, 0, 1, 4):
            args = (b, a, n, orbit, 8, 9, 4, 15)
            assert trial_lists(*args) == brute_lists(*args)
            stats["aligned words"] += 1
    return dict(stats)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(checks())
