/-
  A096303 proof candidate, Lemma 4 (return to the diagonal): the global argument.

  Checkpoints (`v_i ≥ i`) are produced successively: a diagonal step, a checkpoint after
  `cliff`, a priority passage (`k ≥ 9`, dominated by eq. `R`), or a small passage (`k ≤ 8`,
  `short_small`). A history invariant on the times already passed excludes the exceptional
  state (`k = 6`, `r_C = 4`) through the escape argument with its predecessors (`inv_table`).
  Round 3 §7: priority from `k ≥ 9`, so priority endpoints lie near multiples of `2^9`.
-/
import DRShort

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

/-! ## Priority passages (`k ≥ 9`) -/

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

theorem quad_lt_pow (k : Nat) (hk : 9 ≤ k) : (k + 15) + (k + 16) * (k + 2) + 4 * k < 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 9 + j := ⟨k - 9, by omega⟩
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
theorem pass_dom (V : Nat → Int) (Q k lo : Nat) (hk : 9 ≤ k)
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

/-- **Priority passage** (`k ≥ 9`, `u ≤ k + 16`, `v_{i+1} < C`): a checkpoint at
    `C`, `C + 1`, `C + 2` or `C + 5`, all states in between within `2^k` of `C`. -/
theorem priority_pass (V : Nat → Int) (Q k u z : Nat) (hk : 9 ≤ k) (hu1 : 1 ≤ u)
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

/-! ## Small passages, the escape argument and the construction -/

theorem run_of_step (V : Nat → Int) (lo : Nat) (hV : ∀ t, lo ≤ t → V (t + 1) = diagStep t (V t)) :
    ∀ j s, lo ≤ s → V (s + j) = diagRun s j (V s) := by
  intro j
  induction j with
  | zero => intro s _; rfl
  | succ j ih =>
    intro s hs
    rw [show s + (j + 1) = (s + 1) + j by omega, ih (s + 1) (by omega), hV s hs]
    rfl

/-- **Small passage** (`k ≤ 8`, a loss at the first step): `short_small` (round 3 §7), translated by the
    common prefix `Q·2^(k+1)`. Either the exceptional input, or a checkpoint `c'` with every state
    in between nonnegative and lagging by at most 36. -/
theorem small_pass (V : Nat → Int) (Q k u z : Nat) (hk : k < 9) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ k)
    (hz : z < 2 ^ k)
    (hV : ∀ t, Q * 2 ^ (k + 1) + 2 ^ k - u ≤ t → V (t + 1) = diagStep t (V t))
    (hVc : V (Q * 2 ^ (k + 1) + 2 ^ k - u) = ((Q * 2 ^ (k + 1) + 2 ^ k + z : Nat) : Int))
    (hloss : V (Q * 2 ^ (k + 1) + 2 ^ k - u + 1) <
      ((Q * 2 ^ (k + 1) + 2 ^ k - u + 1 : Nat) : Int)) :
    (k = 6 ∧ u = 1 ∧ z = 0) ∨
    ∃ c', Q * 2 ^ (k + 1) + 2 ^ k - u < c' ∧ (c' : Int) ≤ V c' ∧
      V c' < ((Q * 2 ^ (k + 1) + 2 ^ (k + 1) : Nat) : Int) ∧
      ∀ e, Q * 2 ^ (k + 1) + 2 ^ k - u < e → e < c' →
        0 ≤ V e ∧ V e < e ∧ (e : Int) - V e ≤ 36 := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have hV1 := hV _ (Nat.le_refl _)
  rw [hVc] at hV1
  have hnc : ¬ (k ≤ u + 1 ∨ k ≤ z + 2) := by
    intro hc
    have := cliff_checkpoint Q k u z hu1 hu hz hc
    rw [← hV1] at this
    omega
  have hsh0 : diagStep (Q * 2 ^ (k + 1) + 2 ^ k - u) ((Q * 2 ^ (k + 1) + 2 ^ k + z : Nat) : Int) =
      ((Q * 2 ^ (k + 1) : Nat) : Int) + diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int) := by
    rw [show Q * 2 ^ (k + 1) + 2 ^ k - u = Q * 2 ^ (k + 1) + (2 ^ k - u) by omega,
      show Q * 2 ^ (k + 1) + 2 ^ k + z = Q * 2 ^ (k + 1) + (2 ^ k + z) by omega]
    exact diagStep_shift Q k _ _ (by omega) (by omega)
  rw [hsh0] at hV1
  rcases short_small k u z (by omega) (by omega) hu1 (by omega) hu (by omega) hz with h | ⟨_, hsp⟩
  · exfalso; rw [hV1] at hloss; omega
  obtain ⟨n, hpre, hfin⟩ := hsp
  generalize diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int) = w at hV1 hpre hfin
  have hrun : ∀ j, j ≤ n → V (Q * 2 ^ (k + 1) + 2 ^ k - u + 1 + j) =
      ((Q * 2 ^ (k + 1) : Nat) : Int) + diagRun (2 ^ k - u + 1) j w := by
    intro j hj
    rw [run_of_step V _ hV j _ (by omega), hV1,
      show Q * 2 ^ (k + 1) + 2 ^ k - u + 1 = Q * 2 ^ (k + 1) + (2 ^ k - u + 1) by omega]
    apply diagRun_shift Q k j
    intro t ht
    have := hpre t (by omega)
    omega
  rcases hfin with ⟨f1, f2, f3⟩ | ⟨hex, -⟩
  · right
    have hn := hrun n (Nat.le_refl _)
    refine ⟨Q * 2 ^ (k + 1) + 2 ^ k - u + 1 + n, by omega, by omega, by omega, fun e he1 he2 => ?_⟩
    have hj := hrun (e - (Q * 2 ^ (k + 1) + 2 ^ k - u + 1)) (by omega)
    rw [show Q * 2 ^ (k + 1) + 2 ^ k - u + 1 + (e - (Q * 2 ^ (k + 1) + 2 ^ k - u + 1)) = e by omega]
      at hj
    have := hpre (e - (Q * 2 ^ (k + 1) + 2 ^ k - u + 1)) (by omega)
    omega
  · left; exact hex

/-! ## History and the escape argument -/

/-- The priority rule applies at the checkpoint `e`. -/
def PriorityAt (V : Nat → Int) (e : Nat) : Prop :=
  ∃ Q k, IsFrame e (V e).toNat Q k ∧ 9 ≤ k ∧ Q * 2 ^ (k + 1) + 2 ^ k ≤ e + k + 16 ∧
    V (e + 1) < ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int)

/-- What the construction up to the checkpoint `t` records about an earlier time `e`: inside a
    small passage (lag in `(0, 36]`), inside a priority passage (ending by `t`, at most five
    after a multiple of `2^9`), or an inspected checkpoint where the priority rule did not apply. -/
def HistAt (V : Nat → Int) (e t : Nat) : Prop :=
  (V e < e ∧ (e : Int) - V e ≤ 36) ∨
  (∃ c' X, e < c' ∧ c' ≤ t ∧ X * 2 ^ 9 ≤ c' ∧ c' ≤ X * 2 ^ 9 + 5) ∨
  ((e : Int) ≤ V e ∧ ¬ PriorityAt V e)

def Hist (V : Nat → Int) (a t : Nat) : Prop := ∀ e, a ≤ e → e < t → HistAt V e t

theorem HistAt.mono {V : Nat → Int} {e t t' : Nat} (h : HistAt V e t) (ht : t ≤ t') :
    HistAt V e t' := by
  rcases h with h | ⟨c', X, h1, h2, h3, h4⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨c', X, h1, by omega, h3, h4⟩)
  · exact Or.inr (Or.inr h)

theorem predSet_range (l : Nat) (x : Int) (h1 : 57 ≤ l) (h2 : l ≤ 63) (h : x ∈ predSet l) :
    60 ≤ x ∧ x ≤ 69 := by
  rcases (show l = 57 ∨ l = 58 ∨ l = 59 ∨ l = 60 ∨ l = 61 ∨ l = 62 ∨ l = 63 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [predSet] at h <;> omega

/-- **Eq. `escape`.** Before the exceptional state (`D = Q·128`, state `D + 64` at clock `D + 63`)
    the run enters the inverse list from outside `[D, D + 128)` at some `e ∈ [D + 56, D + 62]`,
    `e ≥ a` by the initial margin. -/
theorem escape (V : Nat → Int) (a Q : Nat) (hV : ∀ s, a ≤ s → V (s + 1) = diagStep s (V s))
    (hmargin : a ≤ Q * 128 + 56 ∨ a ≤ 56 ∨ (a : Int) + 16 ≤ V a) (ha : a ≤ Q * 128 + 63)
    (h63 : V (Q * 128 + 63) = ((Q * 128 + 64 : Nat) : Int)) :
    ∃ e, a ≤ e ∧ Q * 128 + 56 ≤ e ∧ e ≤ Q * 128 + 62 ∧
      (V e < ((Q * 128 : Nat) : Int) ∨ ((Q * 128 + 128 : Nat) : Int) ≤ V e) ∧
      ((Q * 128 + 60 : Nat) : Int) ≤ V (e + 1) ∧ V (e + 1) ≤ ((Q * 128 + 69 : Nat) : Int) := by
  have hsh : ∀ l y, l < 128 → y < 128 →
      diagStep (Q * 128 + l) ((Q * 128 + y : Nat) : Int) = ((Q * 128 : Nat) : Int) + diagStep l y := by
    intro l y hl hy
    have h := diagStep_shift Q 6 l y hl hy
    rw [show (2 : Nat) ^ (6 + 1) = 128 from rfl] at h
    exact h
  have chain : ∀ j, j ≤ 7 → a ≤ Q * 128 + 63 - j →
      (∃ e, a ≤ e ∧ Q * 128 + 63 - j ≤ e ∧ e ≤ Q * 128 + 62 ∧
        (V e < ((Q * 128 : Nat) : Int) ∨ ((Q * 128 + 128 : Nat) : Int) ≤ V e) ∧
        ((Q * 128 + 60 : Nat) : Int) ≤ V (e + 1) ∧ V (e + 1) ≤ ((Q * 128 + 69 : Nat) : Int)) ∨
      V (Q * 128 + 63 - j) - ((Q * 128 : Nat) : Int) ∈ predSet (63 - j) := by
    intro j
    induction j with
    | zero =>
      intro _ _
      right
      simp only [Nat.sub_zero]
      rw [h63, show ((Q * 128 + 64 : Nat) : Int) - ((Q * 128 : Nat) : Int) = 64 by omega]
      decide
    | succ j ih =>
      intro hj ha'
      rcases ih (by omega) (by omega) with ⟨e, h1, h2, h3, h4, h5⟩ | hin
      · left; exact ⟨e, h1, by omega, h3, h4, h5⟩
      · have hstep := hV (Q * 128 + 63 - (j + 1)) ha'
        rw [show Q * 128 + 63 - (j + 1) + 1 = Q * 128 + 63 - j by omega] at hstep
        by_cases hin2 : ((Q * 128 : Nat) : Int) ≤ V (Q * 128 + 63 - (j + 1)) ∧
            V (Q * 128 + 63 - (j + 1)) < ((Q * 128 + 128 : Nat) : Int)
        · right
          obtain ⟨y, hy1, hy2⟩ : ∃ y : Nat, V (Q * 128 + 63 - (j + 1)) = ((Q * 128 + y : Nat) : Int) ∧
              y < 128 := ⟨(V (Q * 128 + 63 - (j + 1)) - ((Q * 128 : Nat) : Int)).toNat, by omega, by omega⟩
          rw [hy1, show Q * 128 + 63 - (j + 1) = Q * 128 + (62 - j) by omega,
            hsh (62 - j) y (by omega) hy2] at hstep
          rw [hstep, show ((Q * 128 : Nat) : Int) + diagStep (62 - j) y - ((Q * 128 : Nat) : Int) =
            diagStep (62 - j) y by omega] at hin
          have hinv := (inv_table (62 - j) y (by omega) (by omega) hy2).1
          rw [show 62 - j + 1 = 63 - j by omega] at hinv
          rw [hy1, show 63 - (j + 1) = 62 - j by omega,
            show ((Q * 128 + y : Nat) : Int) - ((Q * 128 : Nat) : Int) = (y : Int) by omega]
          exact hinv hin
        · left
          have hr := predSet_range (63 - j) _ (by omega) (by omega) hin
          refine ⟨Q * 128 + 63 - (j + 1), ha', Nat.le_refl _, by omega, by omega, ?_⟩
          rw [show Q * 128 + 63 - (j + 1) + 1 = Q * 128 + 63 - j by omega]
          omega
  by_cases hA : a ≤ Q * 128 + 56
  · rcases chain 7 (Nat.le_refl _) (by omega) with ⟨e, h1, h2, h3, h4, h5⟩ | hin
    · exact ⟨e, h1, by omega, h3, h4, h5⟩
    · rw [show 63 - 7 = 56 from rfl, show predSet 56 = [] from rfl] at hin
      simp at hin
  · rcases chain (Q * 128 + 63 - a) (by omega) (by omega) with ⟨e, h1, h2, h3, h4, h5⟩ | hin
    · exact ⟨e, h1, by omega, h3, h4, h5⟩
    · rw [show Q * 128 + 63 - (Q * 128 + 63 - a) = a by omega] at hin
      have := predSet_range _ _ (by omega) (by omega) hin
      omega

/-- **The exceptional state is never reached.** At the checkpoint `t = D + 63` with `v_t = D + 64`
    (`k = 6`, `u = 1`, `z = 0`), the escape time `e` contradicts the recorded history. The run
    follows eq. `diag` from `lo ≤ a`; escape times in `[lo, a)` are excluded by `hearly`. -/
theorem no_exception_gen (V : Nat → Int) (m lo a Q : Nat)
    (hV : ∀ s, lo ≤ s → V (s + 1) = diagStep s (V s)) (hla : lo ≤ a)
    (hlo : lo ≤ Q * 128 + 56 ∨ lo ≤ 56 ∨ (lo : Int) + 16 ≤ V lo)
    (hearly : ∀ e, lo ≤ e → e < a → Q * 128 + 56 ≤ e → e ≤ Q * 128 + 62 →
      (V e < ((Q * 128 : Nat) : Int) ∨ ((Q * 128 + 128 : Nat) : Int) ≤ V e) →
      ((Q * 128 + 60 : Nat) : Int) ≤ V (e + 1) → V (e + 1) ≤ ((Q * 128 + 69 : Nat) : Int) → False)
    (ha : a ≤ Q * 128 + 63)
    (h63 : V (Q * 128 + 63) = ((Q * 128 + 64 : Nat) : Int))
    (hH : Hist V a (Q * 128 + 63))
    (hr : ∀ e, a ≤ e → e ≤ Q * 128 + 63 → 0 ≤ V e ∧ V e < ((2 ^ m : Nat) : Int)) : False := by
  obtain ⟨e, h0, h2, h3, h4, h5, h6⟩ := escape V lo Q hV hlo (by omega) h63
  rcases Nat.lt_or_ge e a with hea | h1
  · exact hearly e h0 hea h2 h3 h4 h5 h6
  rcases hH e h1 (by omega) with hl | ⟨c', X, j1, j2, j3, j4⟩ | ⟨hce, hnp⟩
  · omega
  · have hX : X * 2 ^ 9 = 128 * (X * 4) := by
      rw [show (2 : Nat) ^ 9 = 128 * 4 from rfl, Nat.mul_left_comm]
    rw [hX] at j3 j4
    generalize X * 4 = Y at j3 j4
    omega
  · have hre := hr e h1 (by omega)
    obtain ⟨Q', k', hf, -⟩ := frame_exists m e (V e).toNat (by omega) (by omega)
    have hf0 := hf
    unfold IsFrame at hf
    have hk7 : 7 ≤ k' := by
      rcases Nat.lt_or_ge k' 7 with hlt | hge
      · exfalso
        have e1 : (Q + 1) * 2 ^ (6 - k') * 2 ^ (k' + 1) = Q * 128 + 128 := by
          rw [Nat.mul_assoc, ← Nat.pow_add, show 6 - k' + (k' + 1) = 7 by omega,
            show (2 : Nat) ^ 7 = 128 from rfl, Nat.succ_mul]
        exact frame_no_mult hf0 (X := (Q + 1) * 2 ^ (6 - k')) (by rw [e1]; omega) (by rw [e1]; omega)
      · exact hge
    have hC128 : Q' * 2 ^ (k' + 1) + 2 ^ k' = 128 * (Q' * 2 ^ (k' - 6) + 2 ^ (k' - 7)) := by
      have p1 : 2 ^ (k' + 1) = 128 * 2 ^ (k' - 6) := by
        rw [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_add, show 7 + (k' - 6) = k' + 1 by omega]
      have p2 : 2 ^ k' = 128 * 2 ^ (k' - 7) := by
        rw [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_add, show 7 + (k' - 7) = k' by omega]
      rw [p1, p2, Nat.mul_add, Nat.mul_left_comm]
    have hcl := diag_cliff Q' k' (Q' * 2 ^ (k' + 1) + 2 ^ k' - e)
      ((V e).toNat - (Q' * 2 ^ (k' + 1) + 2 ^ k')) (by omega) (by omega) (by omega)
    rw [show Q' * 2 ^ (k' + 1) + 2 ^ k' - (Q' * 2 ^ (k' + 1) + 2 ^ k' - e) = e by omega,
      show Q' * 2 ^ (k' + 1) + 2 ^ k' + ((V e).toNat - (Q' * 2 ^ (k' + 1) + 2 ^ k')) = (V e).toNat by omega,
      show (((V e).toNat : Nat) : Int) = V e by omega, ← hV e (by omega)] at hcl
    generalize Q' * 2 ^ (k' - 6) + 2 ^ (k' - 7) = Y at hC128
    apply hnp
    refine ⟨Q', k', hf0, ?_, ?_, ?_⟩ <;> omega

theorem no_exception (V : Nat → Int) (m a Q : Nat)
    (hV : ∀ s, a ≤ s → V (s + 1) = diagStep s (V s))
    (hmargin : a ≤ 56 ∨ (a : Int) + 16 ≤ V a) (ha : a ≤ Q * 128 + 63)
    (h63 : V (Q * 128 + 63) = ((Q * 128 + 64 : Nat) : Int))
    (hH : Hist V a (Q * 128 + 63))
    (hr : ∀ e, a ≤ e → e ≤ Q * 128 + 63 → 0 ≤ V e ∧ V e < ((2 ^ m : Nat) : Int)) : False :=
  no_exception_gen V m a a Q hV (Nat.le_refl a) (Or.inr hmargin)
    (fun e h1 h2 => absurd h2 (by omega)) ha h63 hH hr

/-- The hypothesis of `return_core` that excludes the exceptional state. -/
def NoExc (V : Nat → Int) (m a : Nat) : Prop :=
  ∀ Q, a ≤ Q * 128 + 63 → V (Q * 128 + 63) = ((Q * 128 + 64 : Nat) : Int) →
    Hist V a (Q * 128 + 63) →
    (∀ e, a ≤ e → e ≤ Q * 128 + 63 → 0 ≤ V e ∧ V e < ((2 ^ m : Nat) : Int)) → False

/-! ## The construction of checkpoints -/

theorem frame_pow9 (Q k : Nat) (hk : 9 ≤ k) :
    (Q * 2 ^ (k - 8) + 2 ^ (k - 9)) * 2 ^ 9 = Q * 2 ^ (k + 1) + 2 ^ k := by
  rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
    show k - 8 + 9 = k + 1 by omega, show k - 9 + 9 = k by omega]

/-- From a checkpoint `t < B` (`B = 2^m`) with the history recorded, the run exits `[0, B)`
    upward at a clock `≤ B`. Strong induction on `B − t`. -/
theorem return_core (V : Nat → Int) (m a : Nat)
    (hV : ∀ s, a ≤ s → V (s + 1) = diagStep s (V s)) (hexc : NoExc V m a) :
    ∀ d t, 2 ^ m - t = d → a ≤ t → t < 2 ^ m → (t : Int) ≤ V t → V t < ((2 ^ m : Nat) : Int) →
      Hist V a t → (∀ e, a ≤ e → e ≤ t → 0 ≤ V e ∧ V e < ((2 ^ m : Nat) : Int)) →
      ∃ c, a ≤ c ∧ c ≤ 2 ^ m ∧ ((2 ^ m : Nat) : Int) ≤ V c ∧
        ∀ e, a ≤ e → e < c → 0 ≤ V e ∧ V e < ((2 ^ m : Nat) : Int) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro t hd hat htB hvt hvB hH hr
  have adv : ∀ c', t < c' → c' ≤ 2 ^ m → (c' : Int) ≤ V c' →
      (∀ e, a ≤ e → e < c' → 0 ≤ V e ∧ V e < ((2 ^ m : Nat) : Int)) → Hist V a c' →
      ∃ c, a ≤ c ∧ c ≤ 2 ^ m ∧ ((2 ^ m : Nat) : Int) ≤ V c ∧
        ∀ e, a ≤ e → e < c → 0 ≤ V e ∧ V e < ((2 ^ m : Nat) : Int) := by
    intro c' h1 h2 h3 h4 h5
    by_cases hx : ((2 ^ m : Nat) : Int) ≤ V c'
    · exact ⟨c', by omega, h2, hx, h4⟩
    · refine ih (2 ^ m - c') (by omega) c' rfl (by omega) (by omega) h3 (by omega) h5 ?_
      intro e he1 he2
      rcases Nat.lt_or_ge e c' with he | he
      · exact h4 e he1 he
      · rw [show e = c' by omega]; exact ⟨by omega, by omega⟩
  rcases (show (t : Int) < V t ∨ (t : Int) = V t by omega) with hlt | heq
  · -- strict: the frame at the highest differing bit
    obtain ⟨Q, k, hf, hb⟩ := frame_exists m t (V t).toNat (by omega) (by omega)
    have hf0 := hf
    unfold IsFrame at hf
    obtain ⟨u, hu1, hu, htu⟩ : ∃ u, 1 ≤ u ∧ u ≤ 2 ^ k ∧ t = Q * 2 ^ (k + 1) + 2 ^ k - u :=
      ⟨Q * 2 ^ (k + 1) + 2 ^ k - t, by omega, by omega, by omega⟩
    obtain ⟨z, hz, hVz⟩ : ∃ z, z < 2 ^ k ∧ V t = ((Q * 2 ^ (k + 1) + 2 ^ k + z : Nat) : Int) :=
      ⟨(V t).toNat - (Q * 2 ^ (k + 1) + 2 ^ k), by omega, by omega⟩
    subst htu
    have hVs : ∀ s, Q * 2 ^ (k + 1) + 2 ^ k - u ≤ s → V (s + 1) = diagStep s (V s) :=
      fun s hs => hV s (by omega)
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hpri : 9 ≤ k ∧ u ≤ k + 16 ∧
        V (Q * 2 ^ (k + 1) + 2 ^ k - u + 1) < ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int)
    · -- priority passage
      obtain ⟨c', h1, h2, h3, h4⟩ := priority_pass V Q k u z hpri.1 hu1 hpri.2.1 hz hVs hVz hpri.2.2
      have hk8 : 8 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ k by omega)
        simpa using this
      have hX := frame_pow9 Q k hpri.1
      apply adv c' (by omega) (by omega) h3
      · intro e he1 he2
        rcases Nat.lt_or_ge (Q * 2 ^ (k + 1) + 2 ^ k - u) e with h | h
        · have := h4 e h (by omega); omega
        · exact hr e he1 (by omega)
      · intro e he1 he2
        rcases Nat.lt_or_ge e (Q * 2 ^ (k + 1) + 2 ^ k - u) with h | h
        · exact (hH e he1 h).mono (by omega)
        · exact Or.inr (Or.inl ⟨c', Q * 2 ^ (k - 8) + 2 ^ (k - 9), by omega, Nat.le_refl _,
            by rw [hX]; omega, by rw [hX]; omega⟩)
    · by_cases hsm : k < 9 ∧
          V (Q * 2 ^ (k + 1) + 2 ^ k - u + 1) < ((Q * 2 ^ (k + 1) + 2 ^ k - u + 1 : Nat) : Int)
      · rcases small_pass V Q k u z hsm.1 hu1 hu hz hVs hVz hsm.2 with ⟨rfl, rfl, rfl⟩ | ⟨c', h1, h2, h3, h4⟩
        · -- the exceptional input: excluded by the history
          exfalso
          have e1 : Q * 2 ^ (6 + 1) + 2 ^ 6 - 1 = Q * 128 + 63 := by
            rw [show (2 : Nat) ^ (6 + 1) = 128 from rfl, show (2 : Nat) ^ 6 = 64 from rfl]; omega
          have e2 : Q * 2 ^ (6 + 1) + 2 ^ 6 + 0 = Q * 128 + 64 := by
            rw [show (2 : Nat) ^ (6 + 1) = 128 from rfl, show (2 : Nat) ^ 6 = 64 from rfl]
          rw [e1] at hH hr hat hVz
          rw [e2] at hVz
          exact hexc Q hat hVz hH hr
        · apply adv c' h1 (by omega) h2
          · intro e he1 he2
            rcases Nat.lt_or_ge (Q * 2 ^ (k + 1) + 2 ^ k - u) e with h | h
            · have := h4 e h he2; omega
            · exact hr e he1 (by omega)
          · intro e he1 he2
            rcases Nat.lt_or_ge e (Q * 2 ^ (k + 1) + 2 ^ k - u) with h | h
            · exact (hH e he1 h).mono (by omega)
            · rcases Nat.lt_or_ge (Q * 2 ^ (k + 1) + 2 ^ k - u) e with h' | h'
              · exact Or.inl (by have := h4 e h' he2; omega)
              · rw [show e = Q * 2 ^ (k + 1) + 2 ^ k - u by omega]
                refine Or.inr (Or.inr ⟨by omega, ?_⟩)
                rintro ⟨Q', k', hf', hk', -, -⟩
                obtain ⟨-, rfl⟩ := frame_unique hf0 hf'
                omega
      · -- an ordinary step: the next time is a checkpoint
        have hchk : ((Q * 2 ^ (k + 1) + 2 ^ k - u + 1 : Nat) : Int) ≤
            V (Q * 2 ^ (k + 1) + 2 ^ k - u + 1) := by
          by_cases hk32 : k < 9
          · exact Int.not_lt.mp (fun h => hsm ⟨hk32, h⟩)
          · by_cases huk : u ≤ k + 16
            · have : ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) ≤ V (Q * 2 ^ (k + 1) + 2 ^ k - u + 1) :=
                Int.not_lt.mp (fun h => hpri ⟨by omega, huk, h⟩)
              omega
            · have := cliff_checkpoint Q k u z hu1 hu hz (Or.inl (by omega))
              rw [← hVz, ← hVs _ (Nat.le_refl _)] at this
              exact this
        apply adv _ (by omega) (by omega) hchk
        · intro e he1 he2; exact hr e he1 (by omega)
        · intro e he1 he2
          rcases Nat.lt_or_ge e (Q * 2 ^ (k + 1) + 2 ^ k - u) with h | h
          · exact (hH e he1 h).mono (by omega)
          · rw [show e = Q * 2 ^ (k + 1) + 2 ^ k - u by omega]
            refine Or.inr (Or.inr ⟨by omega, ?_⟩)
            rintro ⟨Q', k', hf', hk', h2, h3⟩
            obtain ⟨rfl, rfl⟩ := frame_unique hf0 hf'
            exact hpri ⟨hk', by omega, h3⟩
  · -- on the diagonal
    have h1 := hV t hat
    rw [← heq, diag_diagonal] at h1
    apply adv (t + 1) (by omega) (by omega) (by omega)
    · intro e he1 he2; exact hr e he1 (by omega)
    · intro e he1 he2
      rcases Nat.lt_or_ge e t with h | h
      · exact (hH e he1 h).mono (by omega)
      · rw [show e = t by omega]
        refine Or.inr (Or.inr ⟨by omega, ?_⟩)
        rintro ⟨Q', k', hf', -⟩
        unfold IsFrame at hf'
        omega


/-- **Lemma 4 (return to the diagonal).** `B = 2^m`, `0 ≤ a < B`, `a ≤ v_a < B`,
    `a ≤ 56 ∨ v_a ≥ a + 16` ⇒ the first exit from `[0, B)` is upward, at a clock `≤ B`. -/
theorem return_of_margin (m a : Nat) (v : Int) (ha : a < 2 ^ m)
    (hv : (a : Int) ≤ v) (hvB : v < (2 ^ m : Nat)) (hmargin : a ≤ 56 ∨ (a : Int) + 16 ≤ v) :
    ∃ n, a + n ≤ 2 ^ m ∧ ((2 ^ m : Nat) : Int) ≤ diagRun a n v ∧
      ∀ j, j < n → 0 ≤ diagRun a j v ∧ diagRun a j v < (2 ^ m : Nat) := by
  have hstep : ∀ s, a ≤ s → (fun t => diagRun a (t - a) v) (s + 1) =
      diagStep s ((fun t => diagRun a (t - a) v) s) := by
    intro s hs
    show diagRun a (s + 1 - a) v = diagStep s (diagRun a (s - a) v)
    rw [show s + 1 - a = (s - a) + 1 by omega, diagRun_add, show a + (s - a) = s by omega]
    rfl
  have h0 : (fun t => diagRun a (t - a) v) a = v := by
    show diagRun a (a - a) v = v
    rw [Nat.sub_self]; rfl
  obtain ⟨c, h1, h2, h3, h4⟩ := return_core (fun t => diagRun a (t - a) v) m a hstep
    (fun Q => no_exception (fun t => diagRun a (t - a) v) m a Q hstep (by rw [h0]; exact hmargin))
    (2 ^ m - a) a rfl (Nat.le_refl _) ha (by rw [h0]; exact hv)
    (by rw [h0]; exact hvB) (fun e h1 h2 => absurd h2 (by omega))
    (fun e h1 h2 => by rw [show e = a by omega, h0]; omega)
  refine ⟨c - a, by omega, ?_, fun j hj => ?_⟩
  · exact h3
  · have := h4 (a + j) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left] at this
    exact this

/-- Lemma 4 for a general run `V` following eq. `diag` from `a`, with the exception excluded. -/
theorem return_from (V : Nat → Int) (m a : Nat) (hV : ∀ s, a ≤ s → V (s + 1) = diagStep s (V s))
    (hexc : NoExc V m a) (ha : a < 2 ^ m) (hv : (a : Int) ≤ V a) (hvB : V a < ((2 ^ m : Nat) : Int)) :
    ∃ c, a ≤ c ∧ c ≤ 2 ^ m ∧ ((2 ^ m : Nat) : Int) ≤ V c ∧
      ∀ e, a ≤ e → e < c → 0 ≤ V e ∧ V e < ((2 ^ m : Nat) : Int) :=
  return_core V m a hV hexc (2 ^ m - a) a rfl (Nat.le_refl _) ha hv hvB
    (fun e h1 h2 => absurd h2 (by omega)) (fun e h1 h2 => by rw [show e = a by omega]; omega)

end Cand
end DR
