# The zero cycle in large radices

This independent Lean 4.19.0 core project adapts the large-radix proof in
`../../power_family/lean`. It does not depend on a build of that project.

- `ZeroCycle.aligned` proves meeting for b ≥ 17 when b−1 divides both x+d and y+d.
- `ZeroCycle.statement` allows b−1 = 2^a m and assumes m divides both shifted starts.
  In particular m may be the odd part. The proof also works for any partial
  extraction of powers of two. The drift d is any natural number. Zero starts
  are permitted precisely when the drift is positive.
- `ZeroCycle.Radix.basin` allows independent exponents on the two shifted
  starts. It covers exactly the basin of zero under doubling modulo b−1.
  No claim about the other cycles is required for this result.

In PowerShell run `./check.ps1` in this directory. It builds the project and
runs `Check.lean` and `Audit.lean`. The script checks 28 axiom reports and
writes `axioms.txt`. Only propext, Classical.choice and Quot.sound are allowed.
`CycleAudit.allDrifts` and `CycleAudit.zeroClass` state the results for every
function satisfying the digit-append specification and use a separate
iteration convention.

## Changes to the proof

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
