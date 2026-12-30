"""Generate the optional Lean peak checks from the actual obstruction and request tables.

Run with --check to compare against the checked-in sources. The reference
proposals and the generator need no trust. PeakBatch checks their correspondence
with the original rows in the kernel. The separate native files evaluate only
the finite arithmetic tests, producing one proof per part.
"""
import argparse
import ast
from dataclasses import dataclass
from math import gcd
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2] / "lean"
GENERAL = ROOT / "Classification" / "General"
NATIVE = ROOT / "Classification" / "Native"

# Each proposal is a weak coefficient for all b-1 residues, using the same
# floor and entrance as the outer word. They were found by descending from
# max(a)-1 in the two cases a <= 0 and a = 1, using floor_cells.h. A zero
# marks a missing nonpositive case. The first slot is radix 11.
NONPOSITIVE = (
    -2, -2, -2, -3, -3, -3, 0, -3, -3, 0, -3, -3,
    -3, -3, -4, -4, -4, -4, -4, -4, -4, -4, 0, -5,
    -4, -4, -5, -4, -4, -6, -4, -4, -6, -5, -4, -6,
    -4, -5, -6, -5, -5, -6, -5, -5, -7, -5, -6, -6,
    -5, -6, -7, -6, -6, -6, 0, -6, -7, -6, -5, -7,
    -6, -6, -7, -6, -6, -8, -5, -6, -8, -6, -5, -9,
    -6, -6, -9, -7, -6, -10, -5, -7, -10, -7, -5, -11,
    -6, -7, -11, -7, -8, -11, -7, -8, -11, -7, -6, -11,
    -6, -8, -11, -7, -8, -11, -10, -8, -11, -8, -6, -12,
    -6, -10, -12, -7, -7, -13, -10, -8, -13, -10, 0, -14,
    -10, -10, -14, -10, -8, -15, -9, -7, -15, -10, -11, -15,
    -7, -8, -15, -10, -10, -15, -7, -10, -15, -11, -8, -15,
    -12, -13, -16, -10, -8, -16, -11, -14, -17, -12, -9, -17,
    -8, -9, -17, -8, -13, -17, -11, -10, -18, -14, -8, -18,
    -12, -10, -19, -12, -15, -19, -10, -12, -19, -13, -9, -19,
    -12, -9, -21, -10, -10, -19, -15, -12, -20, -11, -13, -20,
    -10, -16, -20, -14, -9, -21, -10, -10, -21, -13, -9, -22,
    -11, -15, -22, -18, -12, -23, -15, -15, -23, -11, -18, -23,
    -13, -12, -24, -11, -15, -24, -10, -14, -24, -15, -10, -24,
    -19, -12, -24, -15, -11, -24, -10, -19, -24, -14, -21, -25,
    -16, -14, -25, -13, -22, -26,
)
POSITIVE = {12: -2, 14: -3, 18: -3, 20: -3, 34: -5, 38: -4, 44: -5, 62: -6, 68: -6, 114: -8}


@dataclass(frozen=True)
class Row:
    b: int
    x: int
    ell: int
    floors: list[int]

    @property
    def choices(self):
        for floor in self.floors[:gcd(self.ell, self.b**4)]:
            a = floor - 1
            ref = POSITIVE[self.b] if a > 0 else NONPOSITIVE[self.b - 11]
            if ref == 0 or a > 1:
                raise ValueError(f"no proposal for b={self.b}, a={a}")
            # A proof at the larger coefficient suffices by comparison.
            yield self.b, max(a, ref), ref


def rows():
    request = re.compile(
        r"^\s*⟨(\d+), (\d+), -?\d+, (?:none|some \(-?\d+\)), "
        r"(\[[^]]*\]|List\.replicate \d+ \(-?\d+\)),", re.M)
    record = re.compile(r"^\s*⟨(\d+), (\d+), (\d+), \d+, ⟨", re.M)
    requests = request.findall((GENERAL / "RequestsInputs.lean").read_text(encoding="utf8"))
    records = record.findall((GENERAL / "ObstructionData.lean").read_text(encoding="utf8"))
    if len(requests) != 1142 or len(records) != len(requests):
        raise ValueError("unexpected number of obstruction or request rows")
    for (b, x, ell), (bb, xx, f) in zip(records, requests, strict=True):
        if (b, x) != (bb, xx):
            raise ValueError(f"unaligned input at {b} {x}")
        b, x, ell = int(b), int(x), int(ell)
        if f.startswith("["):
            floors = ast.literal_eval(f)
        else:
            size, value = map(int, re.findall(r"-?\d+", f))
            floors = [value] * size
        g = gcd(ell, b**4)
        if len(floors) != gcd(ell, b**8) or any(y != floors[i % g] for i, y in enumerate(floors)):
            raise ValueError(f"four-digit group alias mismatch at {b} {x}")
        yield Row(b, x, ell, floors)


def verify_references(data):
    """Optional independent replay of the reference search with the repository C evaluator."""
    from subprocess import check_output
    from tempfile import TemporaryDirectory
    from verify_short_carry import build

    # Replace the period's residue list by the entire residue system before
    # calling the original small(). The Lean tests also range over all D.
    driver = r"""
int main(void) {
    int x, ell, a;
    while (scanf("%d%d%d%d", &b, &x, &ell, &a) == 4) {
        init_group(x, ell, 0);
        H = 6*D + (a > 0 ? a : 0);
        V = H + (a > 0 ? 2 : 1)*D;
        check(V < B && a + 8 <= D && a <= 1);
        l = D;
        for (int i = 0; i < l; ++i) d[i] = i;
        int ref = a-1;
        while (ref > -2*D && !small(ref)) --ref;
        check(small(ref) && small(a-2*D));
        printf("%d %d %d\n", b, a, ref);
    }
    return 0;
}
"""
    proposals = {}
    for row in data:
        for floor in row.floors:
            a = floor - 1
            key = (row.b, a > 0)
            if key not in proposals or proposals[key][-1] < a:
                proposals[key] = row.b, row.x, row.ell, a
    inputs = "".join(f"{b} {x} {ell} {a}\n" for b, x, ell, a in proposals.values())
    scratch = ROOT.parents[1] / "tmp"
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=scratch) as tmp:
        source, exe = Path(tmp) / "refs.c", Path(tmp) / "refs.exe"
        header = Path(__file__).with_name("floor_cells.h").read_text(encoding="utf8")
        source.write_text(header + "\n" + driver, encoding="utf8")
        build(exe, source)
        result = check_output([exe], input=inputs, text=True)
    for (b, _, _, a), line in zip(proposals.values(), result.splitlines(), strict=True):
        ref = POSITIVE[b] if a > 0 else NONPOSITIVE[b - 11]
        if tuple(map(int, line.split())) != (b, a, ref):
            raise ValueError(f"unexpected reference for {b}, {a}: {line}, expected {ref}")
    print(f"Reproduced all {len(proposals)} reference proposals with floor_cells.h")


def batches(data):
    # Preserve the order of Requests.records. The cost is a scheduling hint
    # only. Short tests are paid once per distinct pair in a part.
    chunk, seen, cost = [], set(), 0
    for row in data:
        b = row.b
        keys = list(row.choices)
        if chunk and (cost >= 1_850_000_000 or len(chunk) >= 80):
            yield chunk, cost
            chunk, seen, cost = [], set(), 0
        chunk.append(row)
        for key in keys:
            _, a, ref = key
            if key not in seen:
                cost += 2 * (b-1) * b**2
                seen.add(key)
            runs = 10 * b if b < 128 else (a-ref+1)*(a-ref+2)//2
            cost += (row.ell // len(keys)) * b**2 * (40 + runs)
    if chunk:
        yield chunk, cost


def lean_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def definition(index, chunk, cost):
    choices = {}
    entries = []
    for row in chunk:
        ids = [choices.setdefault(key, len(choices)) for key in row.choices]
        entries.append(f"    ⟨{row.x}, {row.ell}, {lean_list(ids)}⟩")
    refs = [f"    ⟨{b}, {a}, {ref}⟩" for b, a, ref in choices]
    return (f"-- Bases {chunk[0].b} to {chunk[-1].b}, estimated cost {cost}\n"
            f"def part{index:03d} : Part := ⟨[\n" + ",\n".join(refs)
            + "], [\n" + ",\n".join(entries) + "]⟩\n")


def sources(parts):
    notice = "-- Generated by notes/rivers/emit_peaks.py.\n"
    identifiers = [f"{i:03d}" for i in range(len(parts))]
    definitions = "\n".join(definition(i, chunk, cost) for i, (chunk, cost) in enumerate(parts))
    index = ",\n  ".join(f"part{i}" for i in identifiers)
    yield GENERAL / "PeakInputs.lean", f"""import Classification.General.PeakPayload

{notice}namespace Classification.General.PeakBatch

{definitions}
def parts : List Part := [
  {index}]

end Classification.General.PeakBatch
"""
    for i in identifiers:
        yield NATIVE / f"PeakPart{i}.lean", f"""import Classification.General.PeakInputs

{notice}namespace Classification.Native.Peak

open General.PeakBatch

theorem ok{i} : part{i}.test = true := by native_decide

end Classification.Native.Peak
"""
    imports = "\n".join(f"import Classification.Native.PeakPart{i}" for i in identifiers)
    checks = ",\n    ".join(f"ok{i}" for i in identifiers)
    yield NATIVE / "PeakData.lean", f"""import Classification.General.PeakBatch
{imports}

{notice}namespace Classification.Native.Peak

open General General.PeakBatch

theorem checked : parts.all Part.test = true := by
  simp only [parts, List.all_cons, List.all_nil, Bool.true_and,
    {checks}]

theorem all_peaks {{r : Obstruction.Row}} {{d : Requests.Data}} (mem : (r,d) ∈ Requests.records) :
    ∀ i < r.groups, ∃ K, Matched.PeakAt r.b (GroupTiming.localFloor d i-1) K (Matched.Group r i) :=
  all_peaks_of_checked checked mem

theorem covered_key {{r : Obstruction.Row}} {{d : Requests.Data}}
    (hr : r ∈ Obstruction.rows) (hd : d ∈ Requests.estimates)
    (hb : d.b = r.b) (hx : d.x = r.x) : Peaks r d :=
  peaks_by_key checked hr hd hb hx

end Classification.Native.Peak
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the existing sources without writing")
    parser.add_argument("--verify-references", action="store_true", help="also replay the C proposal search")
    args = parser.parse_args()
    data = list(rows())
    if args.verify_references:
        verify_references(data)
    parts = list(batches(data))
    for path, code in sources(parts):
        if args.check:
            if path.read_text(encoding="utf8") != code:
                raise SystemExit(f"out of date: {path}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            if not path.exists() or path.read_text(encoding="utf8") != code:
                path.write_text(code, encoding="utf8", newline="\n")
    print(f"{len(data)} rows, {sum(len(r.floors) for r in data)} groups, "
          f"{sum(len(list(r.choices)) for r in data)} slots, {sum(r.ell for r in data)} phases, "
          f"{len(parts)} parts, estimated cost {sum(cost for _, cost in parts):,}")


if __name__ == "__main__":
    main()
