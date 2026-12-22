# A096303: binary digital river, Lean 4 formalization

Lean 4.19.0, core only (no Mathlib).

Paper: *Coalescence of binary digital rivers*, [doi:10.5281/zenodo.25450294](https://doi.org/10.5281/zenodo.25450294).

```
./check.sh        # lake build + axiom report + sorry check
```

## Modules

- `DRCore.lean`: s₂ lemmas; handoff v1 Lemmas 1.1, 1.2, 2.1, Corollary 2.2, Theorem 3.1;
  the reduction `conjecture_of_certificates`; the verified certificate checker.
  The module is precompiled, so `native_decide` runs native code.
- `DRPhase.lean`: pairwise reduction (`BoxMerge`, `OpenTarget`); appendix F.3 nearest-point
  lemma (P0–P4); the δ = 1 collision class.
- `DRCert.lean`: the K = 64 and K = 1024 certificates (`native_decide`).
- `DRLap.lean`: appendix F.40, the ascending lap lemma `lap_up`; `conjecture_of_scales`
  (certificates at unboundedly many scales, any drift, imply the conjecture);
  `conjecture_of_scales_two` (fixed drift 2 suffices); `verified_below_tower`
  (every n < 2^(2^4000 - 1) meets river 1, from the `native_decide` check BoxMerge 2 4000).
- `DRDensity.lean`: the discrete skeleton of the natural-density route. `absorb` (one-step
  absorption pattern for every gap d), `slot_identity` / `slot_embedded` (the single-coordinate
  control identity Δ_h(i) − Δ_{h+1}(i) = [i = j] and its two-slot A/B form),
  `theoremB_of_theoremA`, and `theoremC` (Theorem A for d = 1 implies that the number of river
  classes meeting [1, N] is 1 + o(log N)). Theorem A itself (H1, H3, H4) is a hypothesis here:
  its proof uses measure theory, which is outside core Lean.
- `DRCompare.lean`: Section 2 of the candidate. The cumulative maximum `G`, the pivot identity,
  the reverse/forward comparison processes and Lemma 2's general part (`revlem_large`).
- `DRKernel.lean`: fuel-based copies of `s₂`, `G` and the reverse process that the kernel can
  evaluate (`decide +kernel`); small numeric facts go through `s2_val`, `G_val`.
- `DRBarrier.lean`: round 3 §§3–4. Eq. (1) `G(2^a + z) ≤ 2^a + max(a − 1, 1 + G(z))`, the barrier
  lemma, `R₀(17) ≤ 24`, `R₀(132) ≤ 157`, coefficient raising `R₁(17) ≤ 2048`, `R₁(132) ≤ 2^34`,
  `R₂(132) ≤ 2^112`, and `R₁(H) ≤ 2^63 + 2^112` for `H ≤ 2^63 + 132` (`rev_mid`).
- `DRFwd.lean`: round 3 §5. `Z₃₆ ≤ 68` and `Z₁₆ ≤ 36` by an intermediate barrier, Lemma 3 for
  `2 ≤ p ≤ 15` (floors 16, 36 and pivots `2^13`, `2^16`).
- `DRDiag.lean`: Section 3. The diagonal recurrence, the local identities at a highest differing
  bit (eqs. `cliff`, `below`, `after`), eq. `R`/`gap`, `EarlyExit`, the exceptional predecessors.
- `DRCarry.lean`: round 3 §6, eq. `gap` for every `k ≥ 9` by single bounds.
- `DRShort.lean`: round 3 §7, small carries `k ≤ 8` by hand, the exceptional predecessors in a
  window, and the check `early` (21 short orbits) in the kernel.
- `DRReturn.lean`: Lemma 4 (return to the diagonal). Frames at the highest differing bit,
  priority (`k ≥ 9`) and small passages, the history invariant with the escape argument
  excluding the exceptional state, and the strong induction over checkpoints.
- `DRCap.lean`: Lemma 3 (`asc`), admissible prefixes and `G(P − 1)`, the leaf block below the
  diagonal (`leaf_below`), the late-start estimate.
- `DRMid.lean`: round 3 §8, Lemma 5 (`cap_of`, `m ≥ 12`): the invariance `v_{P+M} ≤ P + 13` for
  `11 ≤ k ≤ 14` in four-step blocks, the induction `k ≥ 15` (`mid_gen`), and `cap_4096`.
- `DRTwo.lean`: Section 5.1. Rows of an interval with prefix digit sum `c` (both signs follow
  eq. `diag`), positive and negative excursions, the strengthened late start, the general phases
  `gen1`, `gen2`, the starts of the two intervals and the generic theorem `two_common`.
- `DRSigned.lean`: the tower `K_r` (`K₀ = 4096`), the signed recurrence and `P_e(K)`, the exact
  descent and local identities of Proposition 7, Lemma 6 (`special`, `r ≥ 2`) and its coefficient
  0 form `special0` (round 3 §9), and Lemmas 4, 5 in the paper's form.
- `DRDescent.lean`: the initial reduction and the window `signed_window` of Proposition 7
  (ported from `digest/digest1`); clocks with top bit `≥ k` use `rev_top` (round 3 §9).
- `DRBaseHand.lean`, `DRBase.lean`: the base `P₀(4096)` (round 3 §§9–11). `DRBase` bounds the
  trajectory on `t ≤ 3K` (`−2048 ≤ y`, and `y ≤ K + 24` from clock `2^11` by §9). `DRBaseHand`
  follows the two intervals `t = 3K − n`, `2K − n` in the coordinate `V = K − 1 − y` (eq. `diag`
  inside, cap `v ≤ 2061`, the checkpoint and Lemma 4, the late re-entry envelope), then on
  `t = K − n` compresses to `|y − K| ≤ 5` at clock 1930, and the five steps of round 3 §1 give
  `y = 4097` at `t = 2161`. Only short bound sequences are evaluated in the kernel.
- `DRCand.lean`: the proof candidate (`A096303_candidate.tex` with the round 3 changes).
  `DR.Cand.conjecture : ConjectureA` is proved with no `sorry` and no `native_decide`
  (axioms `propext`, `Classical.choice`, `Quot.sound`). Axiom report in `CheckCand.lean`.
- `Statement.lean`: the theorem alone (digit sum, `F`, rivers, meeting), core Lean only, no proofs.
  `Main.lean` proves `A096303.statement : A096303.Statement` from `DR.Cand.conjecture`.
- `Check.lean`: `#print axioms` for every main theorem.

## Status

`A096303.statement` (and `DR.Cand.conjecture`) is proved with no sorry, using only propext,
Classical.choice and Quot.sound. `native_decide` remains only in the earlier, unused modules
`DRCert` and `DRLap`.

Earlier work:

`DR.conjecture_of_openTarget : DR.OpenTarget → DR.ConjectureA` is proved with no sorry, using
only propext, Classical.choice and Quot.sound.
The only unproved statement is `DR.OpenTarget`.
