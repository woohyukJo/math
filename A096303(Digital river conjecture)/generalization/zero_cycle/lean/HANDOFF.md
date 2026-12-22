# The zero cycle from base six onwards

This independent Lean 4.19.0 core project adapts the large-radix proof in
`../../power_family/lean`. It does not depend on a build of that project.

- `ZeroCycle.aligned` proves meeting for b ≥ 17 when b−1 divides both x+d and y+d.
- `ZeroCycle.statement` allows b−1 = 2^a m and assumes m divides both shifted starts.
  In particular m may be the odd part. The proof also works for any partial
  extraction of powers of two. The drift d is any natural number. Zero starts
  are permitted precisely when the drift is positive.
- `ZeroCycle.Short.aligned` and `ZeroCycle.Short.statement` prove the same
  assertions for 6 ≤ b ≤ 16. `CycleAudit.uniform` joins the two ranges
  for an arbitrary digit-sum function specified by appending one digit.
  The all-radix statement including bases 2 through 5 is in
  `../../all_bases/lean/Classification/Basin.lean`.
- `ZeroCycle.Radix.basin` allows independent exponents on the two shifted
  starts. It covers exactly the basin of zero under doubling modulo b−1.
  No claim about the other cycles is required for this result.

In PowerShell run `./check.ps1` in this directory. It builds the project and
runs `Check.lean` and `Audit.lean`. The script checks 42 axiom reports and
writes `axioms.txt`. Only propext, Classical.choice and Quot.sound are allowed.
`CycleAudit.allDrifts` and `CycleAudit.zeroClass` state the results for every
function satisfying the digit-append specification and use a separate
iteration convention.

## Radices 17 and above

The structure `Radix` stores b, D = b−1 and the lower bound on D. The old
alignment delay is zero (`startup`). `Signed.lean` restricts collapse to
states y ≡ t−2 at entry. Its phase lemma propagates this congruence through
both signs. Forward cycles use only eligible sources. The diagonal return
starts in the required phase. `Copy.lean` transports the phase to each
shorter clock.

In `Transfer.lean` an inequality replaces an equality in the gain estimate
so odd D is included. With M=b² and B=b³ the gain over n groups is at least
31 M n² / 64. `TerminalGap.lean` writes D = 32u + 2z + r with r ≤ 1 and uses
four target levels 2u, 5u, 10u and ⌊D/4⌋+6. For D = 16 through 31, `Level.lean` uses the stronger two-digit lower bound within a block and verifies 4b group updates by kernel reduction. `Tower.lean` uses b ≥ 17 and b^(k₀−1) ≥ 17·2^(D+1).

`Geometry.lean` transports the shifted zero residue through ordinary
iterations and across a prefix. The local drift is −1 modulo D, so the
physical coordinate is congruent to 1. `Active.lean` rules out an early
zero displacement at clock 1 by this congruence. `Last.lean` proves that
the final signed word has the required phase. `Prefix.lean` absorbs an
arbitrary fixed drift. `ZeroCycle.lean` uses doubling to reduce the full
basin to aligned inputs.

## Radices 6 through 16

`ZeroCycle/Short/` follows §4 of `../notes/AlignedZero.md`. In this directory
D = b−1, M = b², B = b³, H = 28D. The base-six parameters are
k₀ = 5, p = 6, T = 40 and Δ = 930. The other ten bases use
k₀ = 6, p = 9, T = M+2b and Δ = (8D+1)T.

1. `DigitKernel` and `Walk` bound the forward and backward updates on a
   fixed residue class. The maximum before b³ uses monotonicity on
   that class. For four-digit arguments, only the top four candidates
   can improve the bound. `Inputs0` through `Inputs3` check both directions
   by kernel reduction. The middle blocks use one additional word with
   coefficient −1 and the clock shift described in `Segment`.
2. `ReverseWords` translates negative coefficients into the zero-cost
   comparison. `AlignedBound` uses a separate pivot at B for the short
   logarithmic range. `ShortGuard` verifies five fixed groups of carry
   lengths up to 32. `Guards` uses the pivot B for remaining moderate
   carries and larger powers for the unbounded range. `Cap` handles depths
   5 through 28 by the first short diagonal word and periodic continuation.
3. `GapBound` checks the one-step lower comparison for both signs.
   `TerminalGap` composes segments of at most 128 clocks. The last 2B
   clocks suffice for b = 6 and 4B for the other bases. `Delay` checks
   the first 40 upper increments separately for b = 6.
4. `SeedCheck` encodes y by y + 2B + 2D, allowing a temporary dip below
   −2B. The initial range is [−2B, 2M+2D] with y ≡ −1. The resulting
   single state is checked at each base's own stopping clock. `Bridge`
   applies this to the first signed descent. The second descent and
   the tower use the four-power forward estimate, with a separate
   b⁷ to b⁹ bound for the intermediate sizes. The last physical
   transition is the same aligned argument as for the larger radices.

The build reads the committed Lean sources only. Regenerate the eight
checkpoint files in this directory with `python -B gap_short.py` and
`python -B seed_short.py` using Python 3.10 or newer with assertions
enabled. Each supplied checkpoint is independently checked by Lean.
The gap files form two chains to limit concurrent kernel reductions.
