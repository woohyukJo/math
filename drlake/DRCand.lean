/-
  A096303 proof candidate (`A096303_candidate.tex`, 19 Dec 2026): Lean skeleton.

  Stages 1–3 (HANDOFF "권장 순서" 1–3): the top-level structure, Proposition 7, and
  Lemmas 2, 3, 6 (comparison processes; machinery in `DRCompare`, finite checks in `DRTables`).
  * Section 4, Proposition 7: the step `descent_step` is proved from the analytic hole
    `signed_window` and `P₀(K_r)` (stage 2: the exact descent, i.e. the conjugation of the
    recurrence near `K` to the recurrence at `D = K_r`, is proved). The base `descent_base`
    is `sorry`.
  * Section 5 is split along the paper: the first two intervals push every orbit
    from `[1, N]` into the band (eq. `band`) — `two_intervals` (proved; generic form
    `two_common` in `DRTwo`); the third interval plus `P₁(h)` merges every band point —
    `third_interval` (proved).
  * Everything between those holes and `ConjectureA` is proved here:
    `descent`, `descent_one`, `common_point`, `conjecture_of_commonPoints`, `conjecture`.
  * Lemmas 2, 3, 6 are proved (`revlem_table`, `revlem_mid`, `revlem_large`, `asc`, `special`;
    finite checks by `native_decide`). Lemmas 4, 5 are proved (`return_diag`, `cap`; in `DRReturn`,
    `DRCap`) and used by Section 5.1. The remaining holes are Proposition 7's `descent_base` and
    `signed_window`.

  The parameters (`Ktow`, `hh`, `AA`, `NN`, …) are astronomically large; they are only
  ever unfolded symbolically, never evaluated.
-/
import DRDescent
import DRTwo

namespace DR
namespace Cand

/-- Proposition 7 step, for a fixed `e`, from the window and `P₀(K_r)`. -/
theorem descent_step_e (r e : Nat) (he : e ≤ 1) (hP : Pe 0 (Ktow r)) : Pe e (Ktow (r + 1)) := by
  obtain ⟨d, hd, hD⟩ := Ktow_pow r
  obtain ⟨hsize, h20⟩ := window_size d hd
  have hK : Ktow (r + 1) = 2 ^ (Ktow r + 1) := Ktow_succ r
  have hhalf : Ktow (r + 1) / 2 = 2 ^ Ktow r := by
    rw [hK, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  have hsmall : 2 ^ (Ktow r / 2) ≤ 2 ^ Ktow r := Nat.pow_le_pow_right (by decide) (by omega)
  have hU : 2 ^ Ktow r + 2 ^ (Ktow r / 2) ≤ 2 ^ (2 ^ Ktow r) := by
    have h1 : 2 ^ (Ktow r + 1) ≤ 2 ^ (2 ^ Ktow r) :=
      Nat.pow_le_pow_right (by decide) (lt_two_pow' (Ktow r))
    rw [Nat.pow_succ] at h1
    omega
  -- every start ends as the outer segment applied to `K + run_D z`
  have key : ∀ y : Int,
      -(((8 * Ktow (r + 1)) ^ 10 : Nat) : Int) ≤ y → y ≤ ((20 * Ktow (r + 1) : Nat) : Int) →
      ∃ z : Int, -(((8 * Ktow r) ^ 10 : Nat) : Int) ≤ z ∧ z ≤ ((20 * Ktow r : Nat) : Int) ∧
        signedRun (Ktow (r + 1)) e (2 ^ (Ktow (r + 1) / 2)) y =
          signedSeg (Ktow (r + 1)) e 0 (2 ^ Ktow r)
            (((Ktow (r + 1) : Nat) : Int) + signedRun (Ktow r) 0 (2 ^ (Ktow r / 2)) z) := by
    intro y hy1 hy2
    obtain ⟨z, hz, hz1, hz2⟩ := signed_window r e he y hy1 hy2
    refine ⟨z, hz1, hz2, ?_⟩
    have hsplit : 2 ^ (Ktow (r + 1) / 2) = 2 ^ Ktow r + (2 ^ (Ktow r / 2) +
        (2 ^ (Ktow (r + 1) / 2) - (2 ^ Ktow r + 2 ^ (Ktow r / 2)))) := by
      rw [hhalf]; omega
    rw [signedRun_eq_seg, hsplit, signedSeg_split, signedSeg_split, Nat.zero_add, hz,
      signedRun_eq_seg (Ktow r) 0]
    congr 1
    rw [hK]
    rw [hD] at hz1 hz2 hsmall ⊢
    exact signedSeg_conj (2 ^ d) e (2 ^ (2 ^ d / 2)) ((8 * 2 ^ d) ^ 10) z hsmall hsize hz1
      (by omega)
  intro y₁ y₂ h11 h12 h21 h22
  obtain ⟨z₁, a1, b1, e1⟩ := key y₁ h11 h12
  obtain ⟨z₂, a2, b2, e2⟩ := key y₂ h21 h22
  rw [e1, e2, hP z₁ z₂ a1 b1 a2 b2]

/-- **Proposition 7, base.** `P₀(K₀)`; finite check `base` of `verify.py`
    after the initial reduction (`DRDescent`). -/
theorem descent_base : Pe 0 (Ktow 0) := base_1024

/-- **Proposition 7, step.** `P₀(K_r) ⇒ P₀(K_{r+1}) ∧ P₁(K_{r+1})`. -/
theorem descent_step (r : Nat) (h : Pe 0 (Ktow r)) :
    Pe 0 (Ktow (r + 1)) ∧ Pe 1 (Ktow (r + 1)) :=
  ⟨descent_step_e r 0 (by decide) h, descent_step_e r 1 (by decide) h⟩

/-- `P₀(K_r)` for every `r`. -/
theorem descent (r : Nat) : Pe 0 (Ktow r) := by
  induction r with
  | zero => exact descent_base
  | succ r ih => exact (descent_step r ih).1

/-- `P₁(K_{r+1})` for every `r`; this is what Section 5 consumes. -/
theorem descent_one (r : Nat) : Pe 1 (Ktow (r + 1)) :=
  (descent_step r (descent r)).2

/-! ## The third interval: rows and the signed recurrence (generic in `k`) -/

theorem signedSeg_snoc (K e lo n : Nat) (y : Int) :
    signedSeg K e lo (n + 1) y = signedStep K e (lo + 1) (signedSeg K e (lo + 1) n y) := by
  rw [show n + 1 = 1 + n by omega, signedSeg_split]; rfl

/-- Row `j` of the third interval: the updates `t = A, …, A − j + 1` of eq. `signed`. -/
theorem rowY_succ (K A j : Nat) (y0 : Int) (hj : j < A) :
    signedSeg K 1 (A - (j + 1)) (j + 1) y0 = signedStep K 1 (A - j) (signedSeg K 1 (A - j) j y0) := by
  rw [signedSeg_snoc, show A - (j + 1) + 1 = A - j by omega]

/-- **Bounds in the third interval.** From a band start, the excess over `h` is dominated by the
    reverse process of floor `k` and coefficient 1 (Lemma 6), and the negative coordinate
    `w = −1 − y` by Lemma 3's process of floor `2h`. -/
theorem rows_dom (k h A B : Nat) (hh : h = 2 ^ k) (hA : A = 2 ^ h)
    (hB : RevBound 1 k B) (hBh : B + k + 2 ≤ h) (y0 : Int)
    (hy1 : -(h : Int) - 1 ≤ y0) (hy2 : y0 ≤ (h : Int) + B) :
    ∀ j, 1 ≤ j → j ≤ A →
      ((h : Int) ≤ signedSeg h 1 (A - j) j y0 →
        signedSeg h 1 (A - j) j y0 - h ≤ (runW 1 k h j k : Int)) ∧
      (signedSeg h 1 (A - j) j y0 < 0 →
        -1 - signedSeg h 1 (A - j) j y0 ≤ (ascRun (2 * h) (j - 1) : Int)) := by
  have hh2 : 2 ^ (k + 1) = 2 * h := by rw [Nat.pow_succ, hh]; omega
  have hA1 : 1 ≤ A := by rw [hA]; exact Nat.two_pow_pos _
  have hhA : h < A := by rw [hA]; exact lt_two_pow' h
  intro j
  induction j with
  | zero => intro h0; omega
  | succ j ih =>
    intro _ hjA
    rw [rowY_succ h A j y0 (by omega)]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · -- the first row
      subst hj0
      show ((h : Int) ≤ signedStep h 1 (A - 0) y0 → _) ∧ (signedStep h 1 (A - 0) y0 < 0 → _)
      simp only [Nat.sub_zero, Nat.zero_add]
      have hs1 : s2 (A - 1) = h := by
        have := s2_compl h 0 (Nat.two_pow_pos h); rw [s2_zero, ← hA] at this; simpa using this
      have hsA : s2 A = 1 := by
        have := s2_add_pow h 0 (Nat.two_pow_pos h); rw [s2_zero, Nat.add_zero, ← hA] at this; exact this
      have hrw0 : 0 ≤ (runW 1 k h 1 k : Int) := Int.ofNat_nonneg _
      rw [show signedSeg h 1 A 0 y0 = y0 from rfl]
      unfold signedStep
      by_cases hpos : 0 ≤ y0
      · rw [if_pos hpos, hs1]
        have := s2_le_of_lt_pow (k + 1) y0.toNat (by omega)
        refine ⟨fun _ => by omega, fun _ => ?_⟩
        show _ ≤ ((ascRun (2 * h) 0 : Nat) : Int)
        simp only [ascRun]; omega
      · rw [if_neg hpos, show A - 1 + 1 = A by omega, hsA]
        have := s2_le_of_lt_pow (k + 1) (-1 - y0).toNat (by omega)
        refine ⟨fun _ => by omega, fun _ => ?_⟩
        show _ ≤ ((ascRun (2 * h) 0 : Nat) : Int)
        simp only [ascRun]; omega
    · obtain ⟨ihP, ihN⟩ := ih (by omega) (by omega)
      generalize signedSeg h 1 (A - j) j y0 = Y at ihP ihN
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at ihN ⊢
      have hZ := hB h (i + 1) (by omega)
      have hZk := runW_ge 1 k h (i + 1) k (Nat.le_refl k)
      have hrun : runW 1 k h (i + 1 + 1) k = revStep 1 k (2 ^ h - 1 - (i + 1)) (runW 1 k h (i + 1) k) := rfl
      have hasc : ascRun (2 * h) (i + 1) = max (2 * h) (G (ascRun (2 * h) i) - s2 i) := rfl
      have hc1 : s2 (A - (i + 1)) + s2 i = h := by
        have := s2_compl h i (by omega)
        rw [show 2 ^ h - 1 - i = A - (i + 1) by omega] at this; exact this
      have hc2 : s2 (A - (i + 1) - 1) ≤ h := s2_le_of_lt_pow h _ (by omega)
      rw [hrun, hasc, show 2 ^ h - 1 - (i + 1) = A - (i + 1) - 1 by omega]
      generalize runW 1 k h (i + 1) k = Z at ihP hZ hZk
      generalize ascRun (2 * h) i = W at ihN
      unfold signedStep revStep
      by_cases hpos : 0 ≤ Y
      · rw [if_pos hpos]
        refine ⟨fun hge => ?_, fun hneg => by omega⟩
        rcases (show Y < (h : Int) ∨ (h : Int) ≤ Y by omega) with hlt | hge'
        · have := s2_le_of_lt_pow k Y.toNat (by omega)
          omega
        · have hz := ihP hge'
          have hs := s2_add_pow k (Y.toNat - h) (by omega)
          rw [← hh, show h + (Y.toNat - h) = Y.toNat by omega] at hs
          have := step_le_G (show Y.toNat - h ≤ Z by omega)
          unfold step at this
          omega
      · rw [if_neg hpos, show A - (i + 1) - 1 + 1 = A - (i + 1) by omega]
        refine ⟨fun hge => by omega, fun hneg => ?_⟩
        have hw := ihN (by omega)
        have := step_le_G (show (-1 - Y).toNat ≤ W by omega)
        unfold step at this
        omega

/-- Digit sum of the row prefix: `s(T·A + j − 1) + s(A − j) = c + 1 + h` for `T = 2^(c+1) − 1`,
    `0 ≤ j < A`; at `j = 0` the prefix is `(T − 1)·A + (A − 1)` (second interval, `s(T − 1) = c`). -/
theorem s2_rowpre (c h T j : Nat) (hT : T + 1 = 2 ^ (c + 1)) (hj : j < 2 ^ h) :
    s2 (T * 2 ^ h + j - 1) + s2 (2 ^ h - j) = c + 1 + h := by
  have hc2 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ]; omega
  have hsT : s2 T = c + 1 := by
    have := s2_compl (c + 1) 0 (Nat.two_pow_pos _)
    rw [s2_zero, show 2 ^ (c + 1) - 1 - 0 = T by omega] at this; omega
  have hA1 := Nat.two_pow_pos h
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    have hT1 : 1 ≤ T := by have := Nat.two_pow_pos c; omega
    have hmul := Nat.mul_le_mul_right (2 ^ h) hT1
    have e : T * 2 ^ h + 0 - 1 = (T - 1) * 2 ^ h + (2 ^ h - 1) := by
      rw [Nat.sub_mul, Nat.one_mul]; omega
    rw [e, s2_prefix _ h _ (by omega)]
    have hT2 : T - 1 = 2 * (2 ^ c - 1) := by omega
    have hsc : s2 (2 ^ c - 1) = c := by
      have := s2_compl c 0 (Nat.two_pow_pos _); rw [s2_zero] at this; simpa using this
    have hs1 : s2 (2 ^ h - 1) = h := by
      have := s2_compl h 0 (Nat.two_pow_pos _); rw [s2_zero] at this; simpa using this
    have hsA : s2 (2 ^ h - 0) = 1 := by
      have := s2_add_pow h 0 (Nat.two_pow_pos h); rw [s2_zero, Nat.add_zero] at this
      rw [Nat.sub_zero]; exact this
    rw [hT2, s2_even, hsc, hs1, hsA]; omega
  · rw [show T * 2 ^ h + j - 1 = T * 2 ^ h + (j - 1) by omega, s2_prefix T h (j - 1) (by omega), hsT]
    have := s2_compl h (j - 1) (by omega)
    rw [show 2 ^ h - 1 - (j - 1) = 2 ^ h - j by omega] at this
    omega

/-- **One river step in the third interval** (and from the end of the second): the physical point
    `T·A² + jA + y` (`−A ≤ y < A`, `0 ≤ j < A`) goes to `T·A² + (j+1)A + y'`, `y'` from eq. `signed`
    with `K = h`, `e = 1` at time `t = A − j`. -/
theorem phys_step (c h T j X : Nat) (y : Int) (hT : T + 1 = 2 ^ (c + 1))
    (hcA : c + 1 + h = 2 ^ h) (hj : j < 2 ^ h) (hy1 : -((2 ^ h : Nat) : Int) ≤ y)
    (hy2 : y < ((2 ^ h : Nat) : Int))
    (hX : (X : Int) = ((T * 2 ^ h * 2 ^ h + j * 2 ^ h : Nat) : Int) + y) :
    (step X : Int) = ((T * 2 ^ h * 2 ^ h + (j + 1) * 2 ^ h : Nat) : Int) + signedStep h 1 (2 ^ h - j) y := by
  have hc2 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ]; omega
  have hsT : s2 T = c + 1 := by
    have := s2_compl (c + 1) 0 (Nat.two_pow_pos _)
    rw [s2_zero, show 2 ^ (c + 1) - 1 - 0 = T by omega] at this; omega
  have hsucc : (j + 1) * 2 ^ h = j * 2 ^ h + 2 ^ h := Nat.succ_mul _ _
  have hpre : (T * 2 ^ h + j) * 2 ^ h = T * 2 ^ h * 2 ^ h + j * 2 ^ h := Nat.add_mul _ _ _
  unfold step signedStep
  by_cases hpos : 0 ≤ y
  · rw [if_pos hpos]
    have e : X = (T * 2 ^ h + j) * 2 ^ h + y.toNat := by omega
    rw [e, s2_prefix _ h _ (by omega), s2_prefix T h j hj, hsT]
    have := s2_compl h j hj
    rw [show 2 ^ h - 1 - j = 2 ^ h - j - 1 by omega] at this
    omega
  · rw [if_neg hpos, show 2 ^ h - j - 1 + 1 = 2 ^ h - j by omega]
    have hT1 : 1 ≤ T := by have := Nat.two_pow_pos c; omega
    have hmul := Nat.mul_le_mul_right (2 ^ h) hT1
    have hpre' : (T * 2 ^ h + j - 1) * 2 ^ h = T * 2 ^ h * 2 ^ h + j * 2 ^ h - 2 ^ h := by
      rw [Nat.sub_mul, Nat.one_mul, hpre]
    have hA1 := Nat.two_pow_pos h
    have hM : 2 ^ h ≤ T * 2 ^ h * 2 ^ h := Nat.le_mul_of_pos_left _ (by omega)
    have e : X = (T * 2 ^ h + j - 1) * 2 ^ h + (2 ^ h - 1 - (-1 - y).toNat) := by
      have e0 : X = (T * 2 ^ h * 2 ^ h + j * 2 ^ h - 2 ^ h) + (2 ^ h - 1 - (-1 - y).toNat) := by
        omega
      rw [← hpre'] at e0; exact e0
    rw [e, s2_prefix _ h _ (by omega)]
    have h1 := s2_rowpre c h T j hT hj
    have h2 := s2_compl h (-1 - y).toNat (by omega)
    omega

theorem phys_rows (c h T x0 : Nat) (y0 : Int) (hT : T + 1 = 2 ^ (c + 1)) (hcA : c + 1 + h = 2 ^ h)
    (hx0 : (x0 : Int) = ((T * 2 ^ h * 2 ^ h : Nat) : Int) + y0)
    (hr : ∀ i, i < 2 ^ h → -((2 ^ h : Nat) : Int) ≤ signedSeg h 1 (2 ^ h - i) i y0 ∧
      signedSeg h 1 (2 ^ h - i) i y0 < ((2 ^ h : Nat) : Int)) :
    ∀ j, j ≤ 2 ^ h → (iter step j x0 : Int) =
      ((T * 2 ^ h * 2 ^ h + j * 2 ^ h : Nat) : Int) + signedSeg h 1 (2 ^ h - j) j y0 := by
  intro j
  induction j with
  | zero => intro _; simp only [iter, Nat.zero_mul, Nat.add_zero]; exact hx0
  | succ j ih =>
    intro hj
    rw [iter_succ', rowY_succ h (2 ^ h) j y0 (by omega)]
    exact phys_step c h T j _ _ hT hcA (by omega) (hr j (by omega)).1 (hr j (by omega)).2 (ih (by omega))

/-- **§5.2, generic form.** With `h = 2^k`, `A = 2^h`, `T = 2^(c+1) − 1`, `c + 1 + h = A`, the
    reverse bound `R₁(k) ≤ B` and `P₁(h)`, every start `T·A² + y₀`, `−h − 1 ≤ y₀ ≤ h + B`, reaches
    one common point after `A` steps. -/
theorem third_common (k c T B : Nat) (hk : 10 ≤ k) (hT : T + 1 = 2 ^ (c + 1))
    (hcA : c + 1 + 2 ^ k = 2 ^ 2 ^ k) (hB : RevBound 1 k B) (hB2 : B ≤ 2 * k)
    (hP : Pe 1 (2 ^ k)) :
    ∃ p, ∀ x : Nat, ((T * 2 ^ 2 ^ k * 2 ^ 2 ^ k : Nat) : Int) - ((2 ^ k : Nat) : Int) - 1 ≤ x →
      (x : Int) ≤ ((T * 2 ^ 2 ^ k * 2 ^ 2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) + B →
      OnRiver x p := by
  have hlin := lin_le_pow k hk
  generalize hh : 2 ^ k = h at hcA hP hlin ⊢
  generalize hA : 2 ^ h = A at hcA
  have h2h : 2 ^ (k + 1) = 2 * h := by rw [Nat.pow_succ, hh]; omega
  -- sizes
  have hH3 : (2 * h) ^ 3 = 2 ^ (3 * k + 3) := by rw [← h2h, ← Nat.pow_mul]; congr 1; omega
  have hHA : 2 * (2 * h) ^ 3 ≤ A := by
    have e4 : 2 ^ (3 * k + 4) = 2 * 2 ^ (3 * k + 3) := by
      rw [show 3 * k + 4 = (3 * k + 3) + 1 by omega, Nat.pow_succ]; omega
    rw [hH3, ← hA, ← e4]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hH1 : 2 * h ≤ (2 * h) ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < 2 * h by omega) (show 1 ≤ 3 by decide); simpa using this
  have h8 : (2 * h) ^ 3 < (8 * h) ^ 10 := by
    have e1 : (8 * h) ^ 3 = 64 * (2 * h) ^ 3 := by
      rw [show 8 * h = 4 * (2 * h) by omega, Nat.mul_pow]
    have e2 : (8 * h) ^ 3 ≤ (8 * h) ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hU : 2 * 2 ^ (h / 2) ≤ A := by
    rw [← hA, show 2 * 2 ^ (h / 2) = 2 ^ (h / 2 + 1) by rw [Nat.pow_succ]; omega]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hasc := asc (k + 1) (by omega)
  rw [h2h] at hasc
  refine ⟨((((T * A * A : Nat) : Int) + ((A * A : Nat) : Int) + signedRun h 1 (2 ^ (h / 2)) 0).toNat),
    fun x hx1 hx2 => ?_⟩
  -- the row coordinates of `x`
  have hdom := rows_dom k h A B hh.symm hA.symm hB (by omega) ((x : Int) - ((T * A * A : Nat) : Int))
    (by omega) (by omega)
  have hbd : ∀ i, 1 ≤ i → i ≤ A →
      -1 - ((2 * h) ^ 3 : Nat) ≤ signedSeg h 1 (A - i) i ((x : Int) - ((T * A * A : Nat) : Int)) ∧
      signedSeg h 1 (A - i) i ((x : Int) - ((T * A * A : Nat) : Int)) ≤ (h : Int) + B := by
    intro i hi1 hi2
    obtain ⟨hp, hn⟩ := hdom i hi1 hi2
    have hR := hB h i (by omega)
    have hW := hasc (i - 1)
    constructor
    · by_cases h0 : signedSeg h 1 (A - i) i ((x : Int) - ((T * A * A : Nat) : Int)) < 0
      · have := hn h0; omega
      · omega
    · by_cases h0 : (h : Int) ≤ signedSeg h 1 (A - i) i ((x : Int) - ((T * A * A : Nat) : Int))
      · have := hp h0; omega
      · omega
  have hrows := phys_rows c h T x ((x : Int) - ((T * A * A : Nat) : Int)) hT (by rw [hA]; exact hcA)
    (by rw [hA]; omega) (fun i hi => by
      rw [hA] at hi ⊢
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; show _ ≤ (x : Int) - _ ∧ (x : Int) - _ < _; omega
      · have := hbd i h0 (by omega); omega) A (by omega)
  rw [hA] at hrows
  -- the final coordinate is the `P₁(h)` output
  have hsplit : signedSeg h 1 0 A ((x : Int) - ((T * A * A : Nat) : Int)) = signedRun h 1 (2 ^ (h / 2))
      (signedSeg h 1 (2 ^ (h / 2)) (A - 2 ^ (h / 2)) ((x : Int) - ((T * A * A : Nat) : Int))) := by
    rw [signedRun_eq_seg]
    have := signedSeg_split h 1 0 (2 ^ (h / 2)) (A - 2 ^ (h / 2)) ((x : Int) - ((T * A * A : Nat) : Int))
    rw [show 2 ^ (h / 2) + (A - 2 ^ (h / 2)) = A by omega, Nat.zero_add] at this
    exact this
  rw [Nat.sub_self, hsplit] at hrows
  have hmid := hbd (A - 2 ^ (h / 2)) (by have := Nat.two_pow_pos (h / 2); omega) (by omega)
  rw [show A - (A - 2 ^ (h / 2)) = 2 ^ (h / 2) by omega] at hmid
  have heq := hP (signedSeg h 1 (2 ^ (h / 2)) (A - 2 ^ (h / 2)) ((x : Int) - ((T * A * A : Nat) : Int)))
    0 (by omega) (by omega) (by omega) (by omega)
  rw [heq] at hrows
  exact ⟨A, by omega⟩

/-! ## Section 5 parameters

  For `r = q + 1 ≥ 1`: `k = K_q + 1`, `h = K_r = 2^k`, `A = 2^h`, `c = A − h − 1`,
  `a = 2^(c−1) − 1`, `N = (4a + 1)·A²`. The three intervals of length `A²` start at `N`;
  the third one starts at `N + 2A²`. -/

def kk (q : Nat) : Nat := Ktow q + 1
def hh (q : Nat) : Nat := 2 ^ kk q
def AA (q : Nat) : Nat := 2 ^ hh q
def cc (q : Nat) : Nat := AA q - hh q - 1
def aa (q : Nat) : Nat := 2 ^ (cc q - 1) - 1
def NN (q : Nat) : Nat := (4 * aa q + 1) * AA q ^ 2
/-- Left end of the third interval, `N + 2A²`. -/
def third (q : Nat) : Nat := NN q + 2 * AA q ^ 2

theorem hh_eq (q : Nat) : hh q = Ktow (q + 1) := rfl

/-- Eq. `band`: `x = N + 2A² + y₀` with `−h−1 ≤ y₀ ≤ h + 1.8k`
    (the last bound written as `5·y₀ ≤ 5h + 9k`). -/
def InBand (q x : Nat) : Prop :=
  third q ≤ x + hh q + 1 ∧ 5 * x ≤ 5 * (third q + hh q) + 9 * kk q

/-! ## Section 5 -/

/-- **§5.1 (first two intervals).** Every orbit from `[1, N]` visits the band.
    Uses Lemmas 2–6 and the late-start estimate. -/
theorem two_intervals (q : Nat) :
    ∀ x, 1 ≤ x → x ≤ NN q → ∃ y, InBand q y ∧ OnRiver x y := by
  have hk : 1024 ≤ Ktow q := Ktow_ge q
  have hhk : hh q = 2 ^ kk q := rfl
  have hAh : AA q = 2 ^ hh q := rfl
  have hlin := lin_le_pow (kk q) (by unfold kk; omega)
  have hlinh := lin_le_pow (hh q) (by rw [hhk]; omega)
  rw [← hAh] at hlinh
  have hc : cc q + 1 + hh q = AA q := by unfold cc; omega
  have ha : aa q + 1 = 2 ^ (cc q - 1) := by
    unfold aa; have := Nat.two_pow_pos (cc q - 1); omega
  have hN : NN q = (4 * aa q + 1) * AA q * AA q := by
    unfold NN; rw [Nat.pow_two, Nat.mul_assoc]
  have hthird : third q = (4 * aa q + 3) * AA q * AA q := by
    unfold third NN
    rw [Nat.pow_two, Nat.mul_assoc (4 * aa q + 3), ← Nat.add_mul]
  intro x hx1 hxN
  obtain ⟨X', hr, hlo, hhi⟩ := two_common (kk q) (cc q) (aa q) (9 * kk q / 5) (by unfold kk; omega)
    (by rw [← hhk, ← hAh]; exact hc) ha (special q).1 (by omega) x hx1
    (by rw [← hhk, ← hAh, ← hN]; exact hxN)
  refine ⟨X', ?_, hr⟩
  rw [← hhk, ← hAh, ← hthird] at hlo hhi
  unfold InBand
  omega

/-- **§5.2 (third interval).** Inside the third interval the band coordinate follows eq.
    `signed` with `K = h`, `e = 1`; `P₁(h)` merges all band points. -/
theorem third_interval (q : Nat) (hP : Pe 1 (hh q)) :
    ∃ p, ∀ y, InBand q y → OnRiver y p := by
  have hk : 1024 ≤ Ktow q := Ktow_ge q
  have hhk : hh q = 2 ^ kk q := rfl
  have hAh : AA q = 2 ^ hh q := rfl
  have hlin := lin_le_pow (kk q) (by unfold kk; omega)
  have hlinh := lin_le_pow (hh q) (by rw [hhk]; omega)
  rw [← hAh] at hlinh
  have hc : cc q + 1 + hh q = AA q := by unfold cc; omega
  have hT : 4 * aa q + 3 + 1 = 2 ^ (cc q + 1) := by
    unfold aa
    have e : 2 ^ (cc q + 1) = 4 * 2 ^ (cc q - 1) := by
      rw [show cc q + 1 = 2 + (cc q - 1) by unfold cc; omega, Nat.pow_add]
    have := Nat.two_pow_pos (cc q - 1)
    omega
  have hthird : third q = (4 * aa q + 3) * AA q * AA q := by
    unfold third NN
    rw [Nat.pow_two, Nat.mul_assoc (4 * aa q + 3), ← Nat.add_mul]
  obtain ⟨p, hp⟩ := third_common (kk q) (cc q) (4 * aa q + 3) (9 * kk q / 5) (by unfold kk; omega) hT
    (by rw [← hhk, ← hAh]; exact hc) (special q).1 (by omega) hP
  refine ⟨p, fun x hx => ?_⟩
  unfold InBand at hx
  rw [← hhk, ← hAh, ← hthird] at hp
  exact hp x (by omega) (by omega)

theorem onRiver_trans {a b c : Nat} (h1 : OnRiver a b) (h2 : OnRiver b c) : OnRiver a c := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨i + j, by rw [iter_add, hi, hj]⟩

/-- **§5 conclusion.** All orbits from `[1, N]` share a point. -/
theorem common_point (q : Nat) : ∃ p, ∀ x, 1 ≤ x → x ≤ NN q → OnRiver x p := by
  obtain ⟨p, hp⟩ := third_interval q (by rw [hh_eq]; exact descent_one q)
  refine ⟨p, fun x hx hxN => ?_⟩
  obtain ⟨y, hy, hxy⟩ := two_intervals q x hx hxN
  exact onRiver_trans hxy (hp y hy)

/-- `q ≤ N`, so the Section 5 ranges exhaust all starts. -/
theorem le_NN (q : Nat) : q ≤ NN q := by
  have h1 : q + 1 ≤ hh q := by rw [hh_eq]; exact le_Ktow (q + 1)
  have h2 : hh q < AA q := lt_two_pow' (hh q)
  have hA : 0 < AA q := Nat.two_pow_pos _
  have h3 : AA q ≤ AA q ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ hA
  have h4 : AA q ^ 2 ≤ NN q := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-! ## From common points to the conjecture -/

/-- If every initial segment `[1, N]` of starts, for unboundedly many `N`,
    shares a common point, then every river meets river 1. -/
theorem conjecture_of_commonPoints
    (h : ∀ n0, ∃ N p, n0 ≤ N ∧ ∀ x, 1 ≤ x → x ≤ N → OnRiver x p) : ConjectureA := by
  intro n hn
  obtain ⟨N, p, hN, hall⟩ := h n
  exact ⟨p, hall n hn hN, hall 1 (Nat.le_refl 1) (by omega)⟩

/-- **Theorem 1** of the candidate, modulo the `sorry`s above. -/
theorem conjecture : ConjectureA :=
  conjecture_of_commonPoints fun n0 => by
    obtain ⟨p, hp⟩ := common_point n0
    exact ⟨NN n0, p, le_NN n0, hp⟩

/-! ## Lemmas 2–6

  Lemma 2: `revlem_table` (`DRTables`), `revlem_large` (`DRCompare`), `revlem_mid` (below).
  Lemma 3: `asc` (`DRCap`). Lemma 4: `return_diag` (`DRReturn`). Lemma 5: `cap` (`DRCap`).
  Lemma 6: `special` (below). Lemmas 4, 5 are not yet referenced by `conjecture`. -/


end Cand
end DR
