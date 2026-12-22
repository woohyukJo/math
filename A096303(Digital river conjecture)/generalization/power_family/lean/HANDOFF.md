# Digital rivers in every radix one above a power of two, from base 17 onwards

## Result

The theorem in `PowerFamily.lean` is unconditional. For every natural α ≥ 4, write
b = 2^α + 1 and Tₑ(x) = x + s_b(x) + e. For any fixed natural e, any two
positive starts meet after independently chosen numbers of iterations. For
e > 0 either start may be zero. The zero-drift case is also available as
`PowerFamily.pairwise`.

The proof uses Lean 4.19.0 core. In this directory run `./check.ps1` in PowerShell
to build, run `Check.lean` and `Audit.lean`, check 25 axiom reports and write
`axioms.txt`. The final theorems use only `propext`, `Classical.choice`, and
`Quot.sound`. No table generator, numerical experiments, or lower-radix
proof projects are dependencies. The smallest radix is handled by explicit
inequalities and a short chain of integer comparisons verified by the kernel.

`FamilyAudit.allDrifts` uses a separate digit specification and forward
iteration convention. `FamilyAudit.existsDigitSum` establishes that the
specification is inhabited. `FamilyAudit.gdrc` checks the zero-drift
equivalence with intersection of doubling orbits modulo b−1.

## Organization

All file references below are relative to `PowerFamily/`. The mathematical
source is `../../DigitalRiversOneAboveAPowerOfTwo.tex`. The record `Radix` stores α, b, D and proofs of
D = 2^α, b = D+1 and α ≥ 4. `Core`, `Digits`, and `Phase` prove digit splitting,
complementation, subadditivity, phase monotonicity and phase alignment.

- **Forward comparison (§2).** `Barrier` and `Bar` construct the four-digit
  ceiling. `DriftSum`, `Return`, `Floors`, `Flow`, `SmallForward`, `LagStart`,
  and `LagWord` prove the two return laws. The proof uses a final suffix of
  five groups of length M = b². Summing over a full digit period before
  estimating the last digit gives total drift at most
  5M + Db(15 − 5D/2). Adding the ceiling still gives a strictly negative
  bound for every D ≥ 16. In the aligned diagonal case a restart after the
  first clock of this suffix has sufficient cost to stay at the floor.
  `Support` and `Periodic` convert finite trajectory bounds to closed sets
  for concatenation. `Power` and `FwdBounds` then use induction with
  q = floor((p+4)/4) and J = 3p+1 for p ≥ 8. `MidCycle` proves the stronger
  return at exponent 12 needed for intermediate endpoint estimates.
- **Reverse comparison (§3).** `Reverse`, `LowBlock`, `Reset`, and
  `TwoDigit` construct the aligned two-digit barriers. `Boost` raises the
  coefficient by allowing the earlier excess to decrease one unit at a
  time over the beginning of each repeated block. `Coefficients` uses the
  exponent sequence u₀ = 6, uₙ₊₁ = 2uₙ + n + 9. Its closed form is
  uₙ + n + 10 = 16·2ⁿ. `AlignedBound` and `Unaligned` prove the bounds
  used in the descent. For the latter, with m = floor(log_b X), choose
  n = floor(m/(4D)) directly and absorb the coefficient raises into
  an exponent bounded by b^(m−4).
- **Aligned return and lag (§4).** `Guards`, `Boundary`, `CarryEnd`,
  `Carry`, and `ReturnTheorem` prove upper exit without a negative output.
  The two large-carry cases split at 2P. `CapLate`, `Strict`, `LagShift`,
  and `Cap` prove the endpoint estimate in signed coordinates.
- **Terminal gap (§5).** `Gain` and `Rising` sum complete periods of a
  translated floor function, allowing negative initial shifts.
  `Persistent`, `Transfer`, and `BigGap` prove the result for D ≥ 32.
  `SmallLevel`, `SmallMove`, and `TerminalGap` prove the remaining D = 16
  case. `Long`, `TrapStart`, `Delay`, `TrapBlock`, and `Trap` restore
  the fixed gap at successive powers.
- **Signed states (§§6–8).** `Signed` defines the clock. `Quotient`, `Word`,
  `SeedCost`, and `Seed` handle k₀ = D/4+3. At D = 16 an initial −3D−1 can
  produce −2 after the first update. The proof uses the invariant lower
  bound −3D after that update and does not require immediate nonnegativity.
  Two initial high-cost digit blocks suffice for the positive side.
  `Initial`, `Setup`, `Paired`, `Entries`, `Track`, `Stage`, `Suffix`,
  `Tail`, and `Copy` handle both forms of descent. `FirstDescent` and
  `Bridge` prove the two intermediate collapses. `Tower`, `Sizes`,
  `FirstWord`, `SecondWord`, and `Ascent` finish induction. Scale index
  zero here denotes the manuscript's k₂. For large k the exponent
  floor(k/128) suffices for all size windows.
- **Physical embedding (§9).** `Translate`, `TranslatedGap`, and `Neutral`
  handle the translated diagonal, including times preceding alignment.
  `Geometry`, `Scene`, `Control`, `Travel`, `Active`, and `Blocks` verify
  row transitions, skips and repeated rows. Parity excludes a zero
  displacement at clock 1 for the small active starts. `Physical`, `Last`,
  and `Prefix` connect the final signed word and absorb any prescribed
  nonnegative external drift into a prefix.
