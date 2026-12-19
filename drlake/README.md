# A096303: binary digital river, Lean 4 formalization

Lean 4.19.0, core only (no Mathlib).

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
- `DRCompare.lean` (precompiled), `DRTables.lean`: Section 2 of the candidate. The cumulative
  maximum `G`, the pivot identity, the reverse/forward comparison processes, sound checkers for
  the finite tables (run by `native_decide` in `DRTables`), and Lemma 2's general part.
- `DRDiag.lean` (precompiled), `DRDiagChecks.lean`: Section 3. The diagonal recurrence, the local
  identities at a highest differing bit (eqs. `cliff`, `below`, `after`), and the finite checks
  `carry`, `early`, the inverse table and `cap` with sound checkers.
- `DRReturn.lean`: Lemma 4 (return to the diagonal). Frames at the highest differing bit,
  priority and small passages, the history invariant with the escape argument excluding the
  exceptional state, and the strong induction over checkpoints (`return_of_margin`).
- `DRCap.lean`: Lemma 3 (`asc`) and Lemma 5 (`cap`): admissible prefixes and `G(P − 1)`, the
  leaves `k = 16, 17` (below the diagonal, the `cap` check), the late-start estimate, and the
  recursion `k ≥ 18`.
- `DRTwo.lean`: Section 5.1. Rows of an interval with prefix digit sum `c` (both signs follow
  eq. `diag`), positive and negative excursions, the strengthened late start, the general phases
  `gen1`, `gen2`, the starts of the two intervals and the generic theorem `two_common`.
- `DRSigned.lean`: the tower `K_r`, the signed recurrence and `P_e(K)`, the exact descent and
  local identities of Proposition 7, Lemma 6, and Lemmas 4, 5 in the paper's form.
- `DRDescent.lean`: Proposition 7's base `P₀(1024)` (initial reduction plus the finite check
  `base`) and the analytic window `signed_window`, ported from `digest/digest1`.
- `DRCand.lean`: the proof candidate (`A096303_candidate.tex`). `DR.Cand.conjecture :
  ConjectureA` is proved with no `sorry`. Axiom report in `CheckCand.lean`.
- `Statement.lean`: the theorem alone (digit sum, `F`, rivers, meeting), core Lean only, no proofs.
  `Main.lean` proves `A096303.statement : A096303.Statement` from `DR.Cand.conjecture`.
- `Check.lean`: `#print axioms` for every main theorem.

## Status

`DR.conjecture_of_openTarget : DR.OpenTarget → DR.ConjectureA` is proved with no sorry, using
only propext, Classical.choice and Quot.sound.
The only unproved statement is `DR.OpenTarget`.
