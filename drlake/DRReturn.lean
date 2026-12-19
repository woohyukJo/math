/-
  A096303 proof candidate, Lemma 4 (return to the diagonal): the global argument.

  Checkpoints (`v_i ≥ i`) are produced successively: a diagonal step, a checkpoint after
  `cliff`, a priority passage (`k ≥ 32`, dominated by eq. `R`), or a small passage (`k < 32`,
  the `short` check). A history invariant on the times already passed excludes the
  exceptional state of `short` through the escape argument with the inverse table.
-/
import DRDiagChecks

namespace DR
namespace Cand

/-! ## Frames at the highest differing bit -/

/-- `(Q, k)` is a frame of `e < v`: with `C = Q·2^(k+1) + 2^k`, `e = C − u` (`1 ≤ u ≤ 2^k`)
    and `v = C + z` (`0 ≤ z < 2^k`). -/
def IsFrame (e v Q k : Nat) : Prop :=
  e < Q * 2 ^ (k + 1) + 2 ^ k ∧ Q * 2 ^ (k + 1) + 2 ^ k ≤ e + 2 ^ k ∧
    Q * 2 ^ (k + 1) + 2 ^ k ≤ v ∧ v < Q * 2 ^ (k + 1) + 2 ^ k + 2 ^ k

theorem frame_exists (m : Nat) : ∀ e v, e < v → v < 2 ^ m →
    ∃ Q k, IsFrame e v Q k ∧ Q * 2 ^ (k + 1) + 2 ^ k + 2 ^ k ≤ 2 ^ m := by
  induction m with
  | zero => intro e v h1 h2; simp at h2; omega
  | succ m ih =>
    intro e v hev hv
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    by_cases h1 : v < 2 ^ m
    · obtain ⟨Q, k, hf, hb⟩ := ih e v hev h1
      exact ⟨Q, k, hf, by omega⟩
    · by_cases h2 : e < 2 ^ m
      · refine ⟨0, m, ?_, ?_⟩
        · unfold IsFrame; rw [Nat.zero_mul, Nat.zero_add]; omega
        · rw [Nat.zero_mul, Nat.zero_add]; omega
      · obtain ⟨Q, k, hf, hb⟩ := ih (e - 2 ^ m) (v - 2 ^ m) (by omega) (by omega)
        unfold IsFrame at hf
        have hk : k + 1 ≤ m := by
          rcases Nat.lt_or_ge m (k + 1) with h | h
          · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show m ≤ k by omega)
            omega
          · exact h
        have hpk : 2 ^ (m - (k + 1)) * 2 ^ (k + 1) = 2 ^ m := by
          rw [← Nat.pow_add, show m - (k + 1) + (k + 1) = m by omega]
        have hQ : (Q + 2 ^ (m - (k + 1))) * 2 ^ (k + 1) = Q * 2 ^ (k + 1) + 2 ^ m := by
          rw [Nat.add_mul, hpk]
        refine ⟨Q + 2 ^ (m - (k + 1)), k, ?_, ?_⟩
        · unfold IsFrame; rw [hQ]; omega
        · rw [hQ]; omega

theorem frame_no_mult {e v Q k X : Nat} (hf : IsFrame e v Q k) (h1 : e < X * 2 ^ (k + 1))
    (h2 : X * 2 ^ (k + 1) ≤ v) : False := by
  unfold IsFrame at hf
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have a1 : Q * 2 ^ (k + 1) < X * 2 ^ (k + 1) := by omega
  have a2 : X * 2 ^ (k + 1) < (Q + 1) * 2 ^ (k + 1) := by rw [Nat.succ_mul]; omega
  have := Nat.lt_of_mul_lt_mul_right a1
  have := Nat.lt_of_mul_lt_mul_right a2
  omega

theorem frame_unique {e v Q k Q' k' : Nat} (hf : IsFrame e v Q k) (hf' : IsFrame e v Q' k') :
    Q = Q' ∧ k = k' := by
  have hkk : k = k' := by
    have side : ∀ {Q k Q' k'}, IsFrame e v Q k → IsFrame e v Q' k' → k < k' → False := by
      intro Q k Q' k' hf hf' hlt
      have e1 : 2 ^ (k' + 1) = 2 ^ (k' - k) * 2 ^ (k + 1) := by
        rw [← Nat.pow_add, show k' - k + (k + 1) = k' + 1 by omega]
      have e2 : 2 ^ k' = 2 ^ (k' - k - 1) * 2 ^ (k + 1) := by
        rw [← Nat.pow_add, show k' - k - 1 + (k + 1) = k' by omega]
      have hC : Q' * 2 ^ (k' + 1) + 2 ^ k' = (Q' * 2 ^ (k' - k) + 2 ^ (k' - k - 1)) * 2 ^ (k + 1) := by
        rw [Nat.add_mul, e1, e2, Nat.mul_assoc]
      unfold IsFrame at hf'
      exact frame_no_mult hf (by rw [← hC]; omega) (by rw [← hC]; omega)
    rcases Nat.lt_trichotomy k k' with h | h | h
    · exact absurd (side hf hf' h) id
    · exact h
    · exact absurd (side hf' hf h) id
  subst hkk
  refine ⟨?_, rfl⟩
  unfold IsFrame at hf hf'
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have a1 : Q * 2 ^ (k + 1) < (Q' + 1) * 2 ^ (k + 1) := by rw [Nat.succ_mul]; omega
  have a2 : Q' * 2 ^ (k + 1) < (Q + 1) * 2 ^ (k + 1) := by rw [Nat.succ_mul]; omega
  have := Nat.lt_of_mul_lt_mul_right a1
  have := Nat.lt_of_mul_lt_mul_right a2
  omega

/-! ## Priority passages (`k ≥ 32`) -/

/-- Process the clocks `n + l − 1, …, n` of eq. `R` from `(R, M)`. -/
def carryTop (g : Nat → Nat) (k n : Nat) : Nat → Int → Int → Int × Int
  | 0, R, M => (R, M)
  | l + 1, R, M => carryTop g k n l (carryStep g k (n + l) R) (max M (carryStep g k (n + l) R))

theorem carryFrom_split (g : Nat → Nat) (k n : Nat) : ∀ l R M,
    carryFrom g k (n + l) R M = carryFrom g k n (carryTop g k n l R M).1 (carryTop g k n l R M).2 := by
  intro l
  induction l with
  | zero => intro R M; rfl
  | succ l ih =>
    intro R M
    rw [← Nat.add_assoc]
    simp only [carryFrom, carryTop]
    exact ih _ _

/-- The last processed clock is `n`. -/
theorem carryTop_last (g : Nat → Nat) (k n : Nat) : ∀ l R M,
    (k : Int) - 2 - s2 n ≤ (carryTop g k n (l + 1) R M).1 := by
  intro l
  induction l with
  | zero => intro R M; simp only [carryTop, Nat.add_zero, carryStep]; omega
  | succ l ih => intro R M; simp only [carryTop] at ih ⊢; exact ih _ _

theorem carryTop_le (g : Nat → Nat) (k n : Nat) : ∀ l R M, R ≤ M →
    (carryTop g k n l R M).1 ≤ (carryTop g k n l R M).2 := by
  intro l
  induction l with
  | zero => intro R M h; exact h
  | succ l ih => intro R M _; simp only [carryTop]; exact ih _ _ (by omega)

theorem carryFrom_le (g : Nat → Nat) (k : Nat) : ∀ j R M, R ≤ M →
    (carryFrom g k j R M).1 ≤ (carryFrom g k j R M).2 := by
  intro j
  induction j with
  | zero => intro R M h; exact h
  | succ j ih => intro R M _; simp only [carryFrom]; exact ih _ _ (by omega)

theorem quad_lt_pow (k : Nat) (hk : 32 ≤ k) : (k + 15) + (k + 16) * (k + 2) + 4 * k < 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 32 + j := ⟨k - 32, by omega⟩
  clear hk
  induction j with
  | zero => decide
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.pow_succ]
    have e : ∀ x : Nat, (x + 1 + 16) * (x + 1 + 2) = (x + 16) * (x + 2) + 2 * x + 19 := by
      intro x
      rw [show x + 1 + 16 = (x + 16) + 1 by omega, show x + 1 + 2 = (x + 2) + 1 by omega,
        Nat.succ_mul, Nat.mul_succ]
      omega
    rw [e]
    omega

theorem s2_le_bits (x : Nat) (M : Int) (hx : (x : Int) < M) : s2 x ≤ bitsI M := by
  unfold bitsI
  apply s2_le_of_lt_pow
  have := @Nat.lt_log2_self M.toNat
  omega

/-- **Before `C`.** Along `t = C − j, …, C` the deficit `r_t = C − v_t` stays dominated by eq. `R`
    (cases `below` and `cliff`) and bounded below by `−L_j`, `L_j = (k + 15) + (k + 16 − j)(k + 2)`. -/
theorem pass_dom (V : Nat → Int) (Q k lo : Nat) (hk : 32 ≤ k)
    (hV : ∀ t, lo ≤ t → V (t + 1) = diagStep t (V t)) :
    ∀ j (R M : Int), j ≤ k + 16 → lo + j ≤ Q * 2 ^ (k + 1) + 2 ^ k →
      ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) - V (Q * 2 ^ (k + 1) + 2 ^ k - j) ≤ R → R ≤ M →
      -(((k + 15) + (k + 16 - j) * (k + 2) : Nat) : Int) ≤
        ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) - V (Q * 2 ^ (k + 1) + 2 ^ k - j) →
      (carryFrom G k j R M).2 < 4 * k →
      ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) - V (Q * 2 ^ (k + 1) + 2 ^ k) ≤ (carryFrom G k j R M).1 ∧
      ∀ t, Q * 2 ^ (k + 1) + 2 ^ k - j ≤ t → t ≤ Q * 2 ^ (k + 1) + 2 ^ k →
        -(((k + 15) + (k + 16) * (k + 2) : Nat) : Int) ≤ ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) - V t ∧
        ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) - V t ≤ (carryFrom G k j R M).2 := by
  have hq := quad_lt_pow k hk
  have hCk : 2 ^ k ≤ Q * 2 ^ (k + 1) + 2 ^ k := by omega
  have hk16 : k + 16 ≤ 2 ^ k := by omega
  have hL0 : ∀ j, (k + 16 - j) * (k + 2) ≤ (k + 16) * (k + 2) :=
    fun j => Nat.mul_le_mul_right _ (by omega)
  intro j
  induction j with
  | zero =>
    intro R M _ _ hr hRM hlo hfin
    simp only [Nat.sub_zero, carryFrom] at hr hlo hfin ⊢
    refine ⟨hr, fun t h1 h2 => ?_⟩
    rw [show t = Q * 2 ^ (k + 1) + 2 ^ k by omega]
    have := hL0 0
    simp only [Nat.sub_zero] at this
    omega
  | succ j ih =>
    intro R M hj hlo0 hr hRM hlo hfin
    simp only [carryFrom] at hfin ⊢
    have hMge := carryFrom_M_ge G k j (carryStep G k j R) (max M (carryStep G k j R))
    generalize hC : Q * 2 ^ (k + 1) + 2 ^ k = C at *
    have ht0 : C - (j + 1) + 1 = C - j := by omega
    have hstep := hV (C - (j + 1)) (by omega)
    rw [ht0] at hstep
    have hsj : s2 j ≤ k := s2_le_of_lt_pow k j (by omega)
    have hLs : (k + 16 - j) * (k + 2) = (k + 16 - (j + 1)) * (k + 2) + (k + 2) := by
      rw [show k + 16 - j = (k + 16 - (j + 1)) + 1 by omega, Nat.succ_mul]
    have hLj := hL0 (j + 1)
    -- the new deficit
    have key : ((C : Nat) : Int) - V (C - j) ≤ carryStep G k j R ∧
        -(((k + 15) + (k + 16 - j) * (k + 2) : Nat) : Int) ≤ ((C : Nat) : Int) - V (C - j) := by
      rw [hstep]
      by_cases hpos : 1 ≤ ((C : Nat) : Int) - V (C - (j + 1))
      · -- below `C`: eq. `below`
        generalize hrr : ((C : Nat) : Int) - V (C - (j + 1)) = r at *
        have hr4 : r ≤ 4 * k := by have := carryFrom_M_ge G k j (carryStep G k j R)
                                      (max M (carryStep G k j R)); omega
        have hb := diag_below Q k (j + 1) r.toNat (by omega) (by omega) (by omega) (by omega)
        rw [hC, show C - (j + 1) = C - (j + 1) by rfl, Nat.add_sub_cancel] at hb
        have hV0 : V (C - (j + 1)) = ((C - r.toNat : Nat) : Int) := by omega
        rw [hV0, hb]
        have hG1 := step_le_G (Nat.le_refl (r.toNat - 1))
        have hG2 := G_mono (show r.toNat - 1 ≤ (R - 1).toNat by omega)
        unfold step at hG1
        unfold carryStep
        omega
      · -- at or above `C`: eq. `cliff`
        generalize hrr : ((C : Nat) : Int) - V (C - (j + 1)) = r at *
        have hw : (-r).toNat < 2 ^ k := by omega
        have hcl := diag_cliff Q k (j + 1) (-r).toNat (by omega) (by omega) hw
        rw [hC, Nat.add_sub_cancel] at hcl
        have hV0 : V (C - (j + 1)) = ((C + (-r).toNat : Nat) : Int) := by omega
        have hsw := s2_le_of_lt_pow k (-r).toNat hw
        rw [hV0, hcl]
        unfold carryStep
        omega
    obtain ⟨k1, k2⟩ := key
    obtain ⟨ihA, ihB⟩ := ih (carryStep G k j R) (max M (carryStep G k j R)) (by omega) (by omega)
      k1 (by omega) k2 hfin
    refine ⟨ihA, fun t h1 h2 => ?_⟩
    rcases Nat.lt_or_ge t (C - j) with h | h
    · rw [show t = C - (j + 1) by omega]
      omega
    · exact ihB t h h2

theorem s2_two : s2 2 = 1 := by have := s2_even 1; rw [s2_one] at this; exact this
theorem s2_four : s2 4 = 1 := by have := s2_even 2; rw [s2_two] at this; exact this

/-- **Priority passage** (`k ≥ 32`, `u ≤ k + 16`, `v_{i+1} < C`): a checkpoint at
    `C`, `C + 1`, `C + 2` or `C + 5`, all states in between within `2^k` of `C`. -/
theorem priority_pass (V : Nat → Int) (Q k u z : Nat) (hk : 32 ≤ k) (hu1 : 1 ≤ u)
    (hu : u ≤ k + 16) (hz : z < 2 ^ k)
    (hV : ∀ t, Q * 2 ^ (k + 1) + 2 ^ k - u ≤ t → V (t + 1) = diagStep t (V t))
    (hVc : V (Q * 2 ^ (k + 1) + 2 ^ k - u) = ((Q * 2 ^ (k + 1) + 2 ^ k + z : Nat) : Int))
    (hpri : V (Q * 2 ^ (k + 1) + 2 ^ k - u + 1) < ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int)) :
    ∃ c', Q * 2 ^ (k + 1) + 2 ^ k ≤ c' ∧ c' ≤ Q * 2 ^ (k + 1) + 2 ^ k + 5 ∧ (c' : Int) ≤ V c' ∧
      ∀ t, Q * 2 ^ (k + 1) + 2 ^ k - u < t → t ≤ c' →
        ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) - ((2 ^ k : Nat) : Int) < V t ∧
        V t < ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) := by
  have hq := quad_lt_pow k hk
  have hCk : 2 ^ k ≤ Q * 2 ^ (k + 1) + 2 ^ k := by omega
  -- eq. R split at clock u − 1
  have hsplit := carryFrom_split G k (u - 1) (k + 17 - u) 0 0
  rw [show u - 1 + (k + 17 - u) = k + 16 by omega] at hsplit
  obtain ⟨hgM, hgR⟩ := carry_gap k (by omega)
  rw [hsplit] at hgM hgR
  have hlast := carryTop_last G k (u - 1) (k + 16 - u) 0 0
  rw [show k + 16 - u + 1 = k + 17 - u by omega] at hlast
  have hpl := carryTop_le G k (u - 1) (k + 17 - u) 0 0 (Int.le_refl 0)
  generalize carryTop G k (u - 1) (k + 17 - u) 0 0 = p at hgM hgR hlast hpl
  have hfle := carryFrom_le G k (u - 1) p.1 p.2 hpl
  -- the first step: eq. cliff
  have hcl := diag_cliff Q k u z hu1 (by omega) hz
  have hstep0 := hV _ (Nat.le_refl _)
  rw [hVc] at hstep0
  -- domination up to C
  have hdom := pass_dom V Q k (Q * 2 ^ (k + 1) + 2 ^ k - u) hk hV (u - 1) p.1 p.2 (by omega)
    (by omega)
  rw [show Q * 2 ^ (k + 1) + 2 ^ k - (u - 1) = Q * 2 ^ (k + 1) + 2 ^ k - u + 1 by omega,
    hstep0] at hdom
  obtain ⟨hrC, hrange⟩ := hdom (by omega) hpl (by omega) hgM
  generalize carryFrom G k (u - 1) p.1 p.2 = f at hgM hgR hrC hrange hfle
  have hbits : bitsI f.2 ≤ k := by
    unfold bitsI
    have := log2_lt_of_lt f.2.toNat k (by omega) (by omega)
    omega
  -- steps after C
  have hVa : ∀ j, V (Q * 2 ^ (k + 1) + 2 ^ k + j + 1) =
      diagStep (Q * 2 ^ (k + 1) + 2 ^ k + j) (V (Q * 2 ^ (k + 1) + 2 ^ k + j)) :=
    fun j => hV _ (by omega)
  have hrng := hrange (Q * 2 ^ (k + 1) + 2 ^ k) (by omega) (Nat.le_refl _)
  have hpos : ∀ j r, j < 2 ^ k → 1 ≤ r → r ≤ 2 ^ k →
      V (Q * 2 ^ (k + 1) + 2 ^ k + j) = ((Q * 2 ^ (k + 1) + 2 ^ k - r : Nat) : Int) →
      ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) - V (Q * 2 ^ (k + 1) + 2 ^ k + j + 1) =
        (r : Int) - k + s2 (r - 1) + s2 j := by
    intro j r hj h1 h2 hv
    rw [hVa, hv]; exact diag_after_pos Q k j r hj h1 h2
  have hnp : ∀ j w, j < 2 ^ k → w < 2 ^ k →
      V (Q * 2 ^ (k + 1) + 2 ^ k + j) = ((Q * 2 ^ (k + 1) + 2 ^ k + w : Nat) : Int) →
      ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) - V (Q * 2 ^ (k + 1) + 2 ^ k + j + 1) =
        -(w : Int) - 1 - s2 w + s2 j := by
    intro j w hj hw hv
    rw [hVa, hv]; exact diag_after_nonpos Q k j w hj hw
  have hk2 : (4 : Nat) < 2 ^ k := by omega
  generalize hC : Q * 2 ^ (k + 1) + 2 ^ k = C at *
  have before : ∀ t, C - u < t → t ≤ C →
      (C : Int) - ((2 ^ k : Nat) : Int) < V t ∧ V t < (C : Int) + ((2 ^ k : Nat) : Int) := by
    intro t h1 h2
    have := hrange t (by omega) h2
    omega
  -- r_C ≤ 0: checkpoint at C
  by_cases h0 : (C : Int) - V C ≤ 0
  · exact ⟨C, Nat.le_refl _, by omega, by omega, fun t h1 h2 => before t h1 h2⟩
  -- r_C ≥ 1
  have e0 := hpos 0 ((C : Int) - V C).toNat (by omega) (by omega) (by omega) (by rw [Nat.add_zero]; omega)
  rw [Nat.add_zero, s2_zero, show C + 0 + 1 = C + 1 from rfl] at e0
  have hb0 := s2_le_bits (((C : Int) - V C).toNat - 1) f.2 (by omega)
  by_cases h1 : (C : Int) - V (C + 1) < 0
  · refine ⟨C + 1, by omega, by omega, by omega, fun t ht1 ht2 => ?_⟩
    rcases Nat.lt_or_ge C t with h | h
    · rw [show t = C + 1 by omega]; omega
    · exact before t ht1 h
  by_cases h2 : 1 ≤ (C : Int) - V (C + 1)
  · have e1 := hpos 1 ((C : Int) - V (C + 1)).toNat (by omega) (by omega) (by omega) (by omega)
    rw [s2_one, show C + 1 + 1 = C + 2 from rfl] at e1
    have hb1 := s2_le_bits (((C : Int) - V (C + 1)).toNat - 1) f.2 (by omega)
    refine ⟨C + 2, by omega, by omega, by omega, fun t ht1 ht2 => ?_⟩
    rcases Nat.lt_or_ge C t with h | h
    · rcases (show t = C + 1 ∨ t = C + 2 by omega) with rfl | rfl <;> omega
    · exact before t ht1 h
  -- r_{C+1} = 0: the values 0, 0, 1, 2 − k
  have v1 : V (C + 1) = ((C + 0 : Nat) : Int) := by omega
  have e2 := hnp 1 0 (by omega) (by omega) v1
  rw [s2_zero, s2_one, show C + 1 + 1 = C + 2 from rfl] at e2
  have v2 : V (C + 2) = ((C + 0 : Nat) : Int) := by omega
  have e3 := hnp 2 0 (by omega) (by omega) v2
  rw [s2_zero, s2_two, show C + 2 + 1 = C + 3 from rfl] at e3
  have v3 : V (C + 3) = ((C - 1 + 1 : Nat) : Int) := by omega
  have e4 := hnp 3 0 (by omega) (by omega) (by omega)
  rw [s2_zero, s2_three, show C + 3 + 1 = C + 4 from rfl] at e4
  have v4 : V (C + 4) = ((C - 1 : Nat) : Int) := by omega
  have e5 := hpos 4 1 (by omega) (by omega) (by omega) v4
  rw [s2_zero, s2_four, show C + 4 + 1 = C + 5 from rfl] at e5
  refine ⟨C + 5, by omega, by omega, by omega, fun t ht1 ht2 => ?_⟩
  rcases Nat.lt_or_ge C t with h | h
  · rcases (show t = C + 1 ∨ t = C + 2 ∨ t = C + 3 ∨ t = C + 4 ∨ t = C + 5 by omega)
      with rfl | rfl | rfl | rfl | rfl <;> omega
  · exact before t ht1 h

end Cand
end DR
