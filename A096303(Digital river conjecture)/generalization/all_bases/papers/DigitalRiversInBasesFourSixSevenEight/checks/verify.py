"""Run every finite check of DigitalRiversInBasesFourSixSevenEight.tex.  Python 3.10+, standard library.

    python checks/verify.py            # all checks, three at a time
    python checks/verify.py --jobs 2   # fewer parallel jobs

The generic checks of Sections 2-6 are in common.py and are evaluated here
for the bases and phase sets used in Sections 9-11.  The base-specific
certificates are the scripts that accompany the notes of each base; they
are run in place, at low priority, because several of them read the Lean
data next to them.
"""
import argparse
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled")

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]          # generalization/
sys.path.insert(0, str(HERE))

NOTE_SCRIPTS = {
    "base06/notes": ["verify_six_aligned", "verify_six_cells", "verify_six_fast",
                     "verify_six_forward", "verify_six_grid", "verify_six_half",
                     "verify_six_one", "verify_six_rows", "verify_six_signed",
                     "verify_six_windows"],
    "base07/notes": ["verify_seven_cells", "verify_seven_exit", "verify_seven_grid",
                     "verify_seven_transfers", "verify_seven_window"],
    "base08/notes": ["verify_cubic", "verify_eight_early", "verify_eight_exit",
                     "verify_eight_fifth", "verify_eight_fourth", "verify_eight_gate",
                     "verify_eight_lag", "verify_eight_terminal", "verify_eight_window",
                     "verify_lag_base", "verify_lag_routes", "verify_octal_cost_seed",
                     "verify_octal_gate_cell", "verify_octal_grid", "verify_octal_quartic",
                     "verify_octal_restart", "verify_octal_window", "verify_third_base"],
}
LOCAL_SCRIPTS = ["b4_verify", "b4_crosscheck"]


# ------------------------------------------------------------------ generic
def check_reverse():
    """Section 2: the hypotheses of the polynomial lemma."""
    from common import reverse_word
    out = []
    for b, X0, bound, a1 in ((6, 216, 1124, 14), (7, 343, 1629, 14), (8, 512, 1178, 14)):
        D = b-1
        assert reverse_word(b, 1, X0, bound, b**5)
        assert not reverse_word(b, 1, X0, bound-1, b**5)
        assert min(a for a in range(1, 100) if D*a > X0) >= a1
        assert all(2*b**4*(D*a)**4 <= b**a for a in range(a1, 600))
        out.append(f"b={b}: R_1({X0}) <= {bound}")
    return "reverse: " + "; ".join(out)


def check_words():
    """Section 3 and the calm word data of Sections 9-11."""
    from common import word_scan, words_condition
    rows = []
    for b, c0, E0, phases, peak, end in ((7, 0, 120, (2, 4), 400, 102),
                                         (6, 0, 110, (1, 4), 260, 93),
                                         (6, 1, 60, (2, 3), 272, 49),
                                         (8, 0, 140, (3, 5, 6), 1105, 118),
                                         (8, 1, 140, (1, 2, 4), 1105, 118)):
        got = [word_scan(b, c0, q, E0, b**4, 20*E0) for q in phases]
        assert max(p for p, e in got) <= peak and max(e for p, e in got) <= end, got
        if 19*(b-1)+c0 <= E0:
            words_condition(b, c0, E0, peak, 4)
        rows.append(f"b={b} c0={c0}: {got}")
    return "words: " + "; ".join(rows)


def check_lower(b, c, label, phases):
    from common import lower_data
    rows, nbig, runs, dips = lower_data(b, c, phases, lambda t, z: z+c >= t+1)
    return (f"lower b={b} {label} c={c}: V_m={[rows[m][0] for m in sorted(rows)]}, "
            f"recovery at large orders <= {nbig}, {runs} local runs, {dips} dips")


def six(S):
    return lambda t, q: (-q*pow(3, t, 5)) % 5 in S


GENERIC = [("reverse", check_reverse, ()), ("words", check_words, ())]
for c in (1, 2):
    GENERIC.append((f"lower7c{c}", check_lower, (7, c, "{2,4}", {2, 4})))
for c in (1, 2):
    GENERIC.append((f"lower6A{c}", check_lower, (6, c, "A", six({1, 4}))))
for c in (2, 3):
    GENERIC.append((f"lower6B{c}", check_lower, (6, c, "B", six({2, 3}))))
for c in (1, 2, 3):
    GENERIC.append((f"lower8a{c}", check_lower, (8, c, "{3,5,6}", {3, 5, 6})))
for c in (2, 3, 4):
    GENERIC.append((f"lower8b{c}", check_lower, (8, c, "{1,2,4}", {1, 2, 4})))


# ------------------------------------------------------------------ scripts
LOW = 0x00004000 if os.name == "nt" else 0      # BELOW_NORMAL_PRIORITY_CLASS


def run_script(folder, name):
    start = time.time()
    p = subprocess.run([sys.executable, "-B", name + ".py"], cwd=folder,
                       capture_output=True, text=True, creationflags=LOW)
    tail = (p.stdout.strip().splitlines() or [""])[-1]
    return p.returncode, f"{name}: rc={p.returncode} {time.time()-start:.1f}s {tail[:70]}", p.stderr


def run_generic(name, fn, args):
    start = time.time()
    try:
        msg = fn(*args)
        return 0, f"{msg} ({time.time()-start:.1f}s)", ""
    except AssertionError as e:
        return 1, f"{name}: FAILED {e!r}", ""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=3)
    jobs = ap.parse_args().jobs
    tasks = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for folder, names in NOTE_SCRIPTS.items():
            for n in names:
                tasks.append(pool.submit(run_script, ROOT / folder, n))
        for n in LOCAL_SCRIPTS:
            tasks.append(pool.submit(run_script, HERE, n))
        # the generic checks are cheap; run them in this process
        generic = [run_generic(*g) for g in GENERIC]
        results = generic + [t.result() for t in tasks]
    bad = 0
    for rc, line, err in results:
        print(line)
        if rc:
            bad += 1
            print(err[-2000:])
    print(f"{len(results)} checks, {bad} failed")
    raise SystemExit(1 if bad else 0)


if __name__ == "__main__":
    main()
