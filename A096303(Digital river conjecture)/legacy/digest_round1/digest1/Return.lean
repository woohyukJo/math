/-
  Digest 1 — Lemma 4 (return to the diagonal): global checkpoint argument.
  Uses `frameC Q k := Q * 2^(k+1) + 2^k` to remove boilerplate from `DRReturn`.
-/
import DiagChecks

namespace DR
namespace Cand

/-! ## Frames at the highest differing bit -/

def IsFrame (e v Q k : Nat) : Prop :=
  e < frameC Q k ∧ frameC Q k ≤ e + 2 ^ k ∧ frameC Q k ≤ v ∧ v < frameC Q k + 2 ^ k

theorem frame_exists (m : Nat) : ∀ e v, e < v → v < 2 ^ m →
    ∃ Q k, IsFrame e v Q k ∧ frameC Q k + 2 ^ k ≤ 2 ^ m := by
  induction m with
  | zero => intro _ _ h1 h2; simp at h2; omega
  | succ m ih =>
    intro e v hev hv
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    by_cases h1 : v < 2 ^ m
    · obtain ⟨Q, k, hf, hb⟩ := ih e v hev h1; exact ⟨Q, k, hf, by omega⟩
    · by_cases h2 : e < 2 ^ m
      · exact ⟨0, m, by unfold IsFrame frameC; simp; omega, by unfold frameC; simp; omega⟩
      · obtain ⟨Q, k, hf, hb⟩ := ih (e - 2 ^ m) (v - 2 ^ m) (by omega) (by omega)
        unfold IsFrame frameC at hf; unfold frameC at hb
        have hk : k + 1 ≤ m := by
          rcases Nat.lt_or_ge m (k + 1) with h | h
          · have := pow2_mono (show m ≤ k by omega); omega
          · exact h
        have hQ : (Q + 2 ^ (m - (k + 1))) * 2 ^ (k + 1) = Q * 2 ^ (k + 1) + 2 ^ m := by
          rw [Nat.add_mul, ← Nat.pow_add, show m - (k + 1) + (k + 1) = m by omega]
        exact ⟨Q + 2 ^ (m - (k + 1)), k, by unfold IsFrame frameC; rw [hQ]; omega,
          by unfold frameC; rw [hQ]; omega⟩

theorem frame_no_mult {e v Q k X : Nat} (hf : IsFrame e v Q k) (h1 : e < X * 2 ^ (k + 1))
    (h2 : X * 2 ^ (k + 1) ≤ v) : False := by
  unfold IsFrame frameC at hf
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have := Nat.lt_of_mul_lt_mul_right (show Q * 2 ^ (k + 1) < X * 2 ^ (k + 1) by omega)
  have := Nat.lt_of_mul_lt_mul_right (show X * 2 ^ (k + 1) < (Q + 1) * 2 ^ (k + 1) by rw [Nat.succ_mul]; omega)
  omega

theorem frame_unique {e v Q k Q' k' : Nat} (hf : IsFrame e v Q k) (hf' : IsFrame e v Q' k') :
    Q = Q' ∧ k = k' := by
  have side : ∀ {Q k Q' k'}, IsFrame e v Q k → IsFrame e v Q' k' → k < k' → False := by
    intro Q k Q' k' hf hf' hlt
    have e1 : 2 ^ (k' + 1) = 2 ^ (k' - k) * 2 ^ (k + 1) := by
      rw [← Nat.pow_add, show k' - k + (k + 1) = k' + 1 by omega]
    have e2 : 2 ^ k' = 2 ^ (k' - k - 1) * 2 ^ (k + 1) := by
      rw [← Nat.pow_add, show k' - k - 1 + (k + 1) = k' by omega]
    have hC : frameC Q' k' = (Q' * 2 ^ (k' - k) + 2 ^ (k' - k - 1)) * 2 ^ (k + 1) := by
      unfold frameC; rw [Nat.add_mul, e1, e2, Nat.mul_assoc]
    unfold IsFrame at hf'
    exact frame_no_mult hf (by rw [← hC]; omega) (by rw [← hC]; omega)
  have hkk : k = k' := by
    rcases Nat.lt_trichotomy k k' with h | h | h
    · exact absurd (side hf hf' h) id
    · exact h
    · exact absurd (side hf' hf h) id
  subst hkk; refine ⟨?_, rfl⟩
  unfold IsFrame frameC at hf hf'
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have := Nat.lt_of_mul_lt_mul_right (show Q * 2 ^ (k + 1) < (Q' + 1) * 2 ^ (k + 1) by rw [Nat.succ_mul]; omega)
  have := Nat.lt_of_mul_lt_mul_right (show Q' * 2 ^ (k + 1) < (Q + 1) * 2 ^ (k + 1) by rw [Nat.succ_mul]; omega)
  omega

/-! ## Priority passages (`k ≥ 32`) -/

def carryTop (g : Nat → Nat) (k n : Nat) : Nat → Int → Int → Int × Int
  | 0, R, M => (R, M)
  | l + 1, R, M => carryTop g k n l (carryStep g k (n + l) R) (max M (carryStep g k (n + l) R))

theorem carryFrom_split (g : Nat → Nat) (k n : Nat) : ∀ l R M,
    carryFrom g k (n + l) R M = carryFrom g k n (carryTop g k n l R M).1 (carryTop g k n l R M).2
  | 0, _, _ => rfl
  | l + 1, R, M => by rw [← Nat.add_assoc]; simp only [carryFrom, carryTop]; exact carryFrom_split g k n l _ _

theorem carryTop_last (g : Nat → Nat) (k n : Nat) : ∀ l R M,
    (k : Int) - 2 - s2 n ≤ (carryTop g k n (l + 1) R M).1
  | 0, R, M => by simp only [carryTop, Nat.add_zero, carryStep]; omega
  | l + 1, R, M => by simp only [carryTop]; exact carryTop_last g k n l _ _

theorem carryTop_le (g : Nat → Nat) (k n : Nat) : ∀ l R M, R ≤ M →
    (carryTop g k n l R M).1 ≤ (carryTop g k n l R M).2
  | 0, _, _, h => h
  | l + 1, _, _, _ => carryTop_le g k n l _ _ (by omega)

theorem carryFrom_le (g : Nat → Nat) (k : Nat) : ∀ j R M, R ≤ M →
    (carryFrom g k j R M).1 ≤ (carryFrom g k j R M).2
  | 0, _, _, h => h
  | j + 1, _, _, _ => carryFrom_le g k j _ _ (by omega)

theorem quad_lt_pow (k : Nat) (hk : 32 ≤ k) : (k + 15) + (k + 16) * (k + 2) + 4 * k < 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 32 + j := ⟨k - 32, by omega⟩
  clear hk; induction j with
  | zero => decide
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.pow_succ]
    have e : ∀ x : Nat, (x + 1 + 16) * (x + 1 + 2) = (x + 16) * (x + 2) + 2 * x + 19 := fun x => by
      rw [show x + 1 + 16 = (x + 16) + 1 by omega, show x + 1 + 2 = (x + 2) + 1 by omega,
          Nat.succ_mul, Nat.mul_succ]; omega
    rw [e]; omega

theorem s2_le_bits (x : Nat) (M : Int) (hx : (x : Int) < M) : s2 x ≤ bitsI M := by
  unfold bitsI; apply s2_le_of_lt_pow; have := @Nat.lt_log2_self M.toNat; omega

theorem pass_dom (V : Nat → Int) (Q k lo : Nat) (hk : 32 ≤ k)
    (hV : ∀ t, lo ≤ t → V (t + 1) = diagStep t (V t)) :
    ∀ j (R M : Int), j ≤ k + 16 → lo + j ≤ frameC Q k →
      (frameC Q k : Int) - V (frameC Q k - j) ≤ R → R ≤ M →
      -(((k + 15) + (k + 16 - j) * (k + 2) : Nat) : Int) ≤ (frameC Q k : Int) - V (frameC Q k - j) →
      (carryFrom G k j R M).2 < 4 * k →
      (frameC Q k : Int) - V (frameC Q k) ≤ (carryFrom G k j R M).1 ∧
      ∀ t, frameC Q k - j ≤ t → t ≤ frameC Q k →
        -(((k + 15) + (k + 16) * (k + 2) : Nat) : Int) ≤ (frameC Q k : Int) - V t ∧
        (frameC Q k : Int) - V t ≤ (carryFrom G k j R M).2 := by
  have hq := quad_lt_pow k hk
  have hCk : 2 ^ k ≤ frameC Q k := by unfold frameC; omega
  have hL0 : ∀ j, (k + 16 - j) * (k + 2) ≤ (k + 16) * (k + 2) := fun j => Nat.mul_le_mul_right _ (by omega)
  intro j; induction j with
  | zero =>
    intro R M _ _ hr hRM hlo hfin
    simp only [Nat.sub_zero, carryFrom] at hr hlo hfin ⊢
    exact ⟨hr, fun t h1 h2 => by rw [show t = frameC Q k by omega]; have := hL0 0; simp at this; omega⟩
  | succ j ih =>
    intro R M hj hlo0 hr hRM hlo hfin
    simp only [carryFrom] at hfin ⊢
    have hMge := carryFrom_M_ge G k j (carryStep G k j R) (max M (carryStep G k j R))
    have hstep := hV (frameC Q k - (j + 1)) (by omega)
    rw [show frameC Q k - (j + 1) + 1 = frameC Q k - j by omega] at hstep
    have hsj : s2 j ≤ k := s2_le_of_lt_pow k j (by omega)
    have hLs : (k + 16 - j) * (k + 2) = (k + 16 - (j + 1)) * (k + 2) + (k + 2) := by
      rw [show k + 16 - j = (k + 16 - (j + 1)) + 1 by omega, Nat.succ_mul]
    have hLj := hL0 (j + 1)
    have key : (frameC Q k : Int) - V (frameC Q k - j) ≤ carryStep G k j R ∧
        -(((k + 15) + (k + 16 - j) * (k + 2) : Nat) : Int) ≤ (frameC Q k : Int) - V (frameC Q k - j) := by
      rw [hstep]
      by_cases hpos : 1 ≤ (frameC Q k : Int) - V (frameC Q k - (j + 1))
      · generalize hrr : (frameC Q k : Int) - V (frameC Q k - (j + 1)) = r at *
        have hb := diag_below Q k (j + 1) r.toNat (by omega) (by omega) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at hb
        rw [show V (frameC Q k - (j + 1)) = ((frameC Q k - r.toNat : Nat) : Int) by omega, hb]
        have hG1 := step_le_G (Nat.le_refl (r.toNat - 1))
        have hG2 := G_mono (show r.toNat - 1 ≤ (R - 1).toNat by omega)
        unfold step at hG1; unfold carryStep; omega
      · generalize hrr : (frameC Q k : Int) - V (frameC Q k - (j + 1)) = r at *
        have hw : (-r).toNat < 2 ^ k := by omega
        have hcl := diag_cliff Q k (j + 1) (-r).toNat (by omega) (by omega) hw
        rw [Nat.add_sub_cancel] at hcl
        have hsw := s2_le_of_lt_pow k (-r).toNat hw
        rw [show V (frameC Q k - (j + 1)) = ((frameC Q k + (-r).toNat : Nat) : Int) by omega, hcl]
        unfold carryStep; omega
    obtain ⟨ihA, ihB⟩ := ih (carryStep G k j R) (max M (carryStep G k j R)) (by omega) (by omega)
      key.1 (by omega) key.2 hfin
    refine ⟨ihA, fun t h1 h2 => ?_⟩
    rcases Nat.lt_or_ge t (frameC Q k - j) with h | h
    · rw [show t = frameC Q k - (j + 1) by omega]; omega
    · exact ihB t h h2

theorem priority_pass (V : Nat → Int) (Q k u z : Nat) (hk : 32 ≤ k) (hu1 : 1 ≤ u)
    (hu : u ≤ k + 16) (hz : z < 2 ^ k)
    (hV : ∀ t, frameC Q k - u ≤ t → V (t + 1) = diagStep t (V t))
    (hVc : V (frameC Q k - u) = ((frameC Q k + z : Nat) : Int))
    (hpri : V (frameC Q k - u + 1) < (frameC Q k : Int)) :
    ∃ c', frameC Q k ≤ c' ∧ c' ≤ frameC Q k + 5 ∧ (c' : Int) ≤ V c' ∧
      ∀ t, frameC Q k - u < t → t ≤ c' →
        (frameC Q k : Int) - ((2 ^ k : Nat) : Int) < V t ∧
        V t < (frameC Q k : Int) + ((2 ^ k : Nat) : Int) := by
  have hq := quad_lt_pow k hk
  have hCk : 2 ^ k ≤ frameC Q k := by unfold frameC; omega
  have hsplit := carryFrom_split G k (u - 1) (k + 17 - u) 0 0
  rw [show u - 1 + (k + 17 - u) = k + 16 by omega] at hsplit
  obtain ⟨hgM, hgR⟩ := carry_gap k hk; rw [hsplit] at hgM hgR
  have hlast := carryTop_last G k (u - 1) (k + 16 - u) 0 0
  rw [show k + 16 - u + 1 = k + 17 - u by omega] at hlast
  have hpl := carryTop_le G k (u - 1) (k + 17 - u) 0 0 (Int.le_refl 0)
  generalize carryTop G k (u - 1) (k + 17 - u) 0 0 = p at hgM hgR hlast hpl
  have hfle := carryFrom_le G k (u - 1) p.1 p.2 hpl
  have hcl := diag_cliff Q k u z hu1 (by omega) hz
  have hstep0 := hV _ (Nat.le_refl _); rw [hVc] at hstep0
  have hdom := pass_dom V Q k (frameC Q k - u) hk hV (u - 1) p.1 p.2 (by omega) (by omega)
  rw [show frameC Q k - (u - 1) = frameC Q k - u + 1 by omega, hstep0] at hdom
  obtain ⟨hrC, hrange⟩ := hdom (by omega) hpl (by omega) hgM
  generalize carryFrom G k (u - 1) p.1 p.2 = f at hgM hgR hrC hrange hfle
  have hbits : bitsI f.2 ≤ k := by
    unfold bitsI; have := log2_lt_of_lt f.2.toNat k (by omega) (by omega); omega
  have hVa : ∀ j, V (frameC Q k + j + 1) = diagStep (frameC Q k + j) (V (frameC Q k + j)) :=
    fun j => hV _ (by omega)
  have hpos : ∀ j r, j < 2 ^ k → 1 ≤ r → r ≤ 2 ^ k →
      V (frameC Q k + j) = ((frameC Q k - r : Nat) : Int) →
      (frameC Q k : Int) - V (frameC Q k + j + 1) = (r : Int) - k + s2 (r - 1) + s2 j :=
    fun j r hj h1 h2 hv => by rw [hVa, hv]; exact diag_after_pos Q k j r hj h1 h2
  have hnp : ∀ j w, j < 2 ^ k → w < 2 ^ k →
      V (frameC Q k + j) = ((frameC Q k + w : Nat) : Int) →
      (frameC Q k : Int) - V (frameC Q k + j + 1) = -(w : Int) - 1 - s2 w + s2 j :=
    fun j w hj hw hv => by rw [hVa, hv]; exact diag_after_nonpos Q k j w hj hw
  have hrng := hrange (frameC Q k) (by omega) (Nat.le_refl _)
  have hk2 : (4 : Nat) < 2 ^ k := by omega
  generalize hC : frameC Q k = C at *
  have before : ∀ t, C - u < t → t ≤ C →
      (C : Int) - ((2 ^ k : Nat) : Int) < V t ∧ V t < (C : Int) + ((2 ^ k : Nat) : Int) :=
    fun t h1 h2 => by have := hrange t (by omega) h2; omega
  by_cases h0 : (C : Int) - V C ≤ 0
  · exact ⟨C, Nat.le_refl _, by omega, by omega, before⟩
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
  have e2 := hnp 1 0 (by omega) (by omega) (by omega)
  rw [s2_zero, s2_one, show C + 1 + 1 = C + 2 from rfl] at e2
  have e3 := hnp 2 0 (by omega) (by omega) (by omega)
  rw [s2_zero, s2_two, show C + 2 + 1 = C + 3 from rfl] at e3
  have e4 := hnp 3 0 (by omega) (by omega) (by omega)
  rw [s2_zero, s2_three, show C + 3 + 1 = C + 4 from rfl] at e4
  have e5 := hpos 4 1 (by omega) (by omega) (by omega) (by omega)
  rw [s2_zero, s2_four, show C + 4 + 1 = C + 5 from rfl] at e5
  refine ⟨C + 5, by omega, by omega, by omega, fun t ht1 ht2 => ?_⟩
  rcases Nat.lt_or_ge C t with h | h
  · rcases (show t = C + 1 ∨ t = C + 2 ∨ t = C + 3 ∨ t = C + 4 ∨ t = C + 5 by omega)
      with rfl | rfl | rfl | rfl | rfl <;> omega
  · exact before t ht1 h

/-! ## Small passages, escape argument, and construction -/

theorem run_of_step (V : Nat → Int) (lo : Nat) (hV : ∀ t, lo ≤ t → V (t + 1) = diagStep t (V t)) :
    ∀ j s, lo ≤ s → V (s + j) = diagRun s j (V s)
  | 0, _, _ => rfl
  | j + 1, s, hs => by
    rw [show s + (j + 1) = (s + 1) + j by omega, run_of_step V lo hV j (s + 1) (by omega), hV s hs]; rfl

theorem small_pass (V : Nat → Int) (Q k u z : Nat) (hk : k < 32) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ k)
    (hz : z < 2 ^ k)
    (hV : ∀ t, frameC Q k - u ≤ t → V (t + 1) = diagStep t (V t))
    (hVc : V (frameC Q k - u) = ((frameC Q k + z : Nat) : Int))
    (hloss : V (frameC Q k - u + 1) < ((frameC Q k - u + 1 : Nat) : Int)) :
    (k = 6 ∧ u = 1 ∧ z = 0) ∨
    ∃ c', frameC Q k - u < c' ∧ (c' : Int) ≤ V c' ∧
      V c' < ((Q * 2 ^ (k + 1) + 2 ^ (k + 1) : Nat) : Int) ∧
      ∀ e, frameC Q k - u < e → e < c' → 0 ≤ V e ∧ V e < e ∧ (e : Int) - V e ≤ 36 := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have hCk : 2 ^ k ≤ frameC Q k := by unfold frameC; omega
  have hC2 : Q * 2 ^ (k + 1) + 2 ^ (k + 1) = frameC Q k + 2 ^ k := by unfold frameC; omega
  have hV1 := hV _ (Nat.le_refl _); rw [hVc] at hV1
  have hnc : ¬ (k ≤ u + 1 ∨ k ≤ z + 2) := fun hc => by
    have := cliff_checkpoint Q k u z hu1 hu hz hc; rw [← hV1] at this; omega
  have hsh0 : diagStep (frameC Q k - u) ((frameC Q k + z : Nat) : Int) =
      ((Q * 2 ^ (k + 1) : Nat) : Int) + diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int) := by
    rw [show frameC Q k - u = Q * 2 ^ (k + 1) + (2 ^ k - u) by unfold frameC; omega,
        show frameC Q k + z = Q * 2 ^ (k + 1) + (2 ^ k + z) by unfold frameC; omega]
    exact diagStep_shift Q k _ _ (by omega) (by omega)
  rw [hsh0] at hV1
  rcases short_all k u z (by omega) (by omega) hu1 (by omega) hu (by omega) hz with h | ⟨_, n, hpre, hfin⟩
  · exfalso; rw [hV1] at hloss; omega
  generalize diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int) = w at hV1 hpre hfin
  have hrun : ∀ j, j ≤ n → V (frameC Q k - u + 1 + j) =
      ((Q * 2 ^ (k + 1) : Nat) : Int) + diagRun (2 ^ k - u + 1) j w := fun j hj => by
    rw [run_of_step V _ hV j _ (by omega), hV1,
        show frameC Q k - u + 1 = Q * 2 ^ (k + 1) + (2 ^ k - u + 1) by unfold frameC; omega]
    apply diagRun_shift Q k j; intro t ht; have := hpre t (by omega); omega
  rcases hfin with ⟨f1, f2, f3⟩ | ⟨hex, -⟩
  · right
    have hn := hrun n (Nat.le_refl _)
    refine ⟨frameC Q k - u + 1 + n, by omega, by omega, by omega, fun e he1 he2 => ?_⟩
    have hj := hrun (e - (frameC Q k - u + 1)) (by omega)
    rw [show frameC Q k - u + 1 + (e - (frameC Q k - u + 1)) = e by omega] at hj
    have := hpre (e - (frameC Q k - u + 1)) (by omega); omega
  · left; exact hex

def PriorityAt (V : Nat → Int) (e : Nat) : Prop :=
  ∃ Q k, IsFrame e (V e).toNat Q k ∧ 32 ≤ k ∧ frameC Q k ≤ e + k + 16 ∧ V (e + 1) < (frameC Q k : Int)

def HistAt (V : Nat → Int) (e t : Nat) : Prop :=
  (V e < e ∧ (e : Int) - V e ≤ 36) ∨
  (∃ c' X, e < c' ∧ c' ≤ t ∧ X * 2 ^ 32 ≤ c' ∧ c' ≤ X * 2 ^ 32 + 5) ∨
  ((e : Int) ≤ V e ∧ ¬ PriorityAt V e)

def Hist (V : Nat → Int) (a t : Nat) : Prop := ∀ e, a ≤ e → e < t → HistAt V e t

theorem HistAt.mono {V : Nat → Int} {e t t' : Nat} (h : HistAt V e t) (ht : t ≤ t') : HistAt V e t' := by
  rcases h with h | ⟨c', X, h1, h2, h3, h4⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨c', X, h1, by omega, h3, h4⟩)
  · exact Or.inr (Or.inr h)

theorem predSet_range (l : Nat) (x : Int) (h1 : 57 ≤ l) (h2 : l ≤ 63) (h : x ∈ predSet l) :
    60 ≤ x ∧ x ≤ 69 := by
  rcases (show l = 57 ∨ l = 58 ∨ l = 59 ∨ l = 60 ∨ l = 61 ∨ l = 62 ∨ l = 63 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [predSet] at h <;> omega

theorem escape (V : Nat → Int) (a Q : Nat) (hV : ∀ s, a ≤ s → V (s + 1) = diagStep s (V s))
    (hmargin : a ≤ 56 ∨ (a : Int) + 16 ≤ V a) (ha : a ≤ Q * 128 + 63)
    (h63 : V (Q * 128 + 63) = ((Q * 128 + 64 : Nat) : Int)) :
    ∃ e, a ≤ e ∧ Q * 128 + 56 ≤ e ∧ e ≤ Q * 128 + 62 ∧
      (V e < ((Q * 128 : Nat) : Int) ∨ ((Q * 128 + 128 : Nat) : Int) ≤ V e) ∧
      ((Q * 128 + 60 : Nat) : Int) ≤ V (e + 1) ∧ V (e + 1) ≤ ((Q * 128 + 69 : Nat) : Int) := by
  have hsh : ∀ l y, l < 128 → y < 128 →
      diagStep (Q * 128 + l) ((Q * 128 + y : Nat) : Int) = ((Q * 128 : Nat) : Int) + diagStep l y :=
    fun l y hl hy => by simpa [show (2 : Nat) ^ (6 + 1) = 128 from rfl] using diagStep_shift Q 6 l y hl hy
  have chain : ∀ j, j ≤ 7 → a ≤ Q * 128 + 63 - j →
      (∃ e, a ≤ e ∧ Q * 128 + 63 - j ≤ e ∧ e ≤ Q * 128 + 62 ∧
        (V e < ((Q * 128 : Nat) : Int) ∨ ((Q * 128 + 128 : Nat) : Int) ≤ V e) ∧
        ((Q * 128 + 60 : Nat) : Int) ≤ V (e + 1) ∧ V (e + 1) ≤ ((Q * 128 + 69 : Nat) : Int)) ∨
      V (Q * 128 + 63 - j) - ((Q * 128 : Nat) : Int) ∈ predSet (63 - j) := by
    intro j; induction j with
    | zero =>
      intro _ _; right; simp only [Nat.sub_zero]
      rw [h63, show ((Q * 128 + 64 : Nat) : Int) - ((Q * 128 : Nat) : Int) = 64 by omega]; decide
    | succ j ih =>
      intro hj ha'
      rcases ih (by omega) (by omega) with ⟨e, h1, h2, h3, h4, h5⟩ | hin
      · exact Or.inl ⟨e, h1, by omega, h3, h4, h5⟩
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
        · left; have hr := predSet_range (63 - j) _ (by omega) (by omega) hin
          refine ⟨Q * 128 + 63 - (j + 1), ha', Nat.le_refl _, by omega, by omega, ?_⟩
          rw [show Q * 128 + 63 - (j + 1) + 1 = Q * 128 + 63 - j by omega]; omega
  by_cases hA : a ≤ Q * 128 + 56
  · rcases chain 7 (Nat.le_refl _) (by omega) with ⟨e, h1, h2, h3, h4, h5⟩ | hin
    · exact ⟨e, h1, by omega, h3, h4, h5⟩
    · simp [predSet] at hin
  · rcases chain (Q * 128 + 63 - a) (by omega) (by omega) with ⟨e, h1, h2, h3, h4, h5⟩ | hin
    · exact ⟨e, h1, by omega, h3, h4, h5⟩
    · rw [show Q * 128 + 63 - (Q * 128 + 63 - a) = a by omega] at hin
      have := predSet_range _ _ (by omega) (by omega) hin; omega

def EscapeAt (V : Nat → Int) (a Q : Nat) : Prop :=
  ∃ e, a ≤ e ∧ Q * 128 + 56 ≤ e ∧ e ≤ Q * 128 + 62 ∧
    (V e < ((Q * 128 : Nat) : Int) ∨ ((Q * 128 + 128 : Nat) : Int) ≤ V e) ∧
    ((Q * 128 + 60 : Nat) : Int) ≤ V (e + 1) ∧ V (e + 1) ≤ ((Q * 128 + 69 : Nat) : Int)

theorem no_exception (V : Nat → Int) (m a Q : Nat)
    (hV : ∀ s, a ≤ s → V (s + 1) = diagStep s (V s))
    (hesc : EscapeAt V a Q) (ha : a ≤ Q * 128 + 63)
    (hH : Hist V a (Q * 128 + 63))
    (hr : ∀ e, a ≤ e → e ≤ Q * 128 + 63 → 0 ≤ V e ∧ V e < ((2 ^ m : Nat) : Int)) : False := by
  obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := hesc
  rcases hH e h1 (by omega) with hl | ⟨c', X, j1, j2, j3, j4⟩ | ⟨hce, hnp⟩
  · omega
  · have hX : X * 2 ^ 32 = 128 * (X * 2 ^ 25) := by
      rw [show (2 : Nat) ^ 32 = 128 * 2 ^ 25 from rfl, Nat.mul_left_comm]
    rw [hX] at j3 j4; generalize X * 2 ^ 25 = Y at j3 j4; omega
  · have hre := hr e h1 (by omega)
    obtain ⟨Q', k', hf, -⟩ := frame_exists m e (V e).toNat (by omega) (by omega)
    have hf0 := hf; unfold IsFrame at hf
    have hk7 : 7 ≤ k' := by
      rcases Nat.lt_or_ge k' 7 with hlt | hge
      · exfalso
        have e1 : (Q + 1) * 2 ^ (6 - k') * 2 ^ (k' + 1) = Q * 128 + 128 := by
          rw [Nat.mul_assoc, ← Nat.pow_add, show 6 - k' + (k' + 1) = 7 by omega,
              show (2 : Nat) ^ 7 = 128 from rfl, Nat.succ_mul]
        exact frame_no_mult hf0 (X := (Q + 1) * 2 ^ (6 - k')) (by rw [e1]; omega) (by rw [e1]; omega)
      · exact hge
    have hC128 : frameC Q' k' = 128 * (Q' * 2 ^ (k' - 6) + 2 ^ (k' - 7)) := by
      unfold frameC
      have p1 : 2 ^ (k' + 1) = 128 * 2 ^ (k' - 6) := by
        rw [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_add, show 7 + (k' - 6) = k' + 1 by omega]
      have p2 : 2 ^ k' = 128 * 2 ^ (k' - 7) := by
        rw [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_add, show 7 + (k' - 7) = k' by omega]
      rw [p1, p2, Nat.mul_add, Nat.mul_left_comm]
    have hcl := diag_cliff Q' k' (frameC Q' k' - e) ((V e).toNat - frameC Q' k') (by omega) (by omega) (by omega)
    rw [show frameC Q' k' - (frameC Q' k' - e) = e by omega,
        show frameC Q' k' + ((V e).toNat - frameC Q' k') = (V e).toNat by omega,
        show (((V e).toNat : Nat) : Int) = V e by omega, ← hV e h1] at hcl
    generalize Q' * 2 ^ (k' - 6) + 2 ^ (k' - 7) = Y at hC128
    exact hnp ⟨Q', k', hf0, by omega, by omega, by omega⟩

theorem frame_pow32 (Q k : Nat) (hk : 32 ≤ k) :
    (Q * 2 ^ (k - 31) + 2 ^ (k - 32)) * 2 ^ 32 = frameC Q k := by
  unfold frameC; rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
    show k - 31 + 32 = k + 1 by omega, show k - 32 + 32 = k by omega]

theorem return_core (V : Nat → Int) (m a : Nat)
    (hV : ∀ s, a ≤ s → V (s + 1) = diagStep s (V s))
    (hesc : ∀ Q, a ≤ Q * 128 + 63 → Q * 128 + 63 < 2 ^ m →
      V (Q * 128 + 63) = ((Q * 128 + 64 : Nat) : Int) → EscapeAt V a Q) :
    ∀ d t, 2 ^ m - t = d → a ≤ t → t < 2 ^ m → (t : Int) ≤ V t → V t < ((2 ^ m : Nat) : Int) →
      Hist V a t → (∀ e, a ≤ e → e ≤ t → 0 ≤ V e ∧ V e < ((2 ^ m : Nat) : Int)) →
      ∃ c, a ≤ c ∧ c ≤ 2 ^ m ∧ ((2 ^ m : Nat) : Int) ≤ V c ∧
        ∀ e, a ≤ e → e < c → 0 ≤ V e ∧ V e < ((2 ^ m : Nat) : Int) := by
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
  intro t hd hat htB hvt hvB hH hr
  have adv : ∀ c', t < c' → c' ≤ 2 ^ m → (c' : Int) ≤ V c' →
      (∀ e, a ≤ e → e < c' → 0 ≤ V e ∧ V e < ((2 ^ m : Nat) : Int)) → Hist V a c' →
      ∃ c, a ≤ c ∧ c ≤ 2 ^ m ∧ ((2 ^ m : Nat) : Int) ≤ V c ∧
        ∀ e, a ≤ e → e < c → 0 ≤ V e ∧ V e < ((2 ^ m : Nat) : Int) := fun c' h1 h2 h3 h4 h5 =>
    if hx : ((2 ^ m : Nat) : Int) ≤ V c' then ⟨c', by omega, h2, hx, h4⟩
    else ih (2 ^ m - c') (by omega) c' rfl (by omega) (by omega) h3 (by omega) h5 fun e he1 he2 =>
      if he : e < c' then h4 e he1 he else by rw [show e = c' by omega]; exact ⟨by omega, by omega⟩
  rcases (show (t : Int) < V t ∨ (t : Int) = V t by omega) with hlt | heq
  · obtain ⟨Q, k, hf, hb⟩ := frame_exists m t (V t).toNat (by omega) (by omega)
    have hf0 := hf; unfold IsFrame at hf
    obtain ⟨u, hu1, hu, htu⟩ : ∃ u, 1 ≤ u ∧ u ≤ 2 ^ k ∧ t = frameC Q k - u :=
      ⟨frameC Q k - t, by omega, by omega, by omega⟩
    obtain ⟨z, hz, hVz⟩ : ∃ z, z < 2 ^ k ∧ V t = ((frameC Q k + z : Nat) : Int) :=
      ⟨(V t).toNat - frameC Q k, by omega, by omega⟩
    subst htu
    have hVs : ∀ s, frameC Q k - u ≤ s → V (s + 1) = diagStep s (V s) := fun s hs => hV s (by omega)
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hCk : 2 ^ k ≤ frameC Q k := by unfold frameC; omega
    have hC2 : Q * 2 ^ (k + 1) + 2 ^ (k + 1) = frameC Q k + 2 ^ k := by unfold frameC; omega
    by_cases hpri : 32 ≤ k ∧ u ≤ k + 16 ∧ V (frameC Q k - u + 1) < (frameC Q k : Int)
    · obtain ⟨c', h1, h2, h3, h4⟩ := priority_pass V Q k u z hpri.1 hu1 hpri.2.1 hz hVs hVz hpri.2.2
      have hk8 : 8 ≤ 2 ^ k := by simpa using pow2_mono (show 3 ≤ k by omega)
      have hX := frame_pow32 Q k hpri.1
      refine adv c' (by omega) (by omega) h3 (fun e he1 he2 => ?_) (fun e he1 he2 => ?_)
      · rcases Nat.lt_or_ge (frameC Q k - u) e with h | h
        · have := h4 e h (by omega); omega
        · exact hr e he1 (by omega)
      · rcases Nat.lt_or_ge e (frameC Q k - u) with h | h
        · exact (hH e he1 h).mono (by omega)
        · exact Or.inr (Or.inl ⟨c', Q * 2 ^ (k - 31) + 2 ^ (k - 32), by omega, Nat.le_refl _,
            by rw [hX]; omega, by rw [hX]; omega⟩)
    · by_cases hsm : k < 32 ∧ V (frameC Q k - u + 1) < ((frameC Q k - u + 1 : Nat) : Int)
      · rcases small_pass V Q k u z hsm.1 hu1 hu hz hVs hVz hsm.2 with ⟨rfl, rfl, rfl⟩ | ⟨c', h1, h2, h3, h4⟩
        · exfalso
          have e1 : frameC Q 6 - 1 = Q * 128 + 63 := by
            unfold frameC; rw [show (2 : Nat) ^ (6 + 1) = 128 from rfl, show (2 : Nat) ^ 6 = 64 from rfl]; omega
          have e2 : frameC Q 6 + 0 = Q * 128 + 64 := by
            unfold frameC; rw [show (2 : Nat) ^ (6 + 1) = 128 from rfl, show (2 : Nat) ^ 6 = 64 from rfl]
          rw [e1] at hH hr hat hVz; rw [e2] at hVz
          exact no_exception V m a Q hV (hesc Q hat (by omega) hVz) hat hH hr
        · refine adv c' h1 (by omega) h2 (fun e he1 he2 => ?_) (fun e he1 he2 => ?_)
          · rcases Nat.lt_or_ge (frameC Q k - u) e with h | h
            · have := h4 e h he2; omega
            · exact hr e he1 (by omega)
          · rcases Nat.lt_or_ge e (frameC Q k - u) with h | h
            · exact (hH e he1 h).mono (by omega)
            · rcases Nat.lt_or_ge (frameC Q k - u) e with h' | h'
              · exact Or.inl (by have := h4 e h' he2; omega)
              · rw [show e = frameC Q k - u by omega]
                refine Or.inr (Or.inr ⟨by omega, ?_⟩)
                rintro ⟨Q', k', hf', hk', -, -⟩; obtain ⟨-, rfl⟩ := frame_unique hf0 hf'; omega
      · have hchk : ((frameC Q k - u + 1 : Nat) : Int) ≤ V (frameC Q k - u + 1) := by
          by_cases hk32 : k < 32
          · exact Int.not_lt.mp fun h => hsm ⟨hk32, h⟩
          · by_cases huk : u ≤ k + 16
            · have := Int.not_lt.mp fun h => hpri ⟨by omega, huk, h⟩; omega
            · have := cliff_checkpoint Q k u z hu1 hu hz (Or.inl (by omega))
              rw [← hVz, ← hVs _ (Nat.le_refl _)] at this; exact this
        refine adv _ (by omega) (by omega) hchk (fun e he1 he2 => hr e he1 (by omega)) (fun e he1 he2 => ?_)
        rcases Nat.lt_or_ge e (frameC Q k - u) with h | h
        · exact (hH e he1 h).mono (by omega)
        · rw [show e = frameC Q k - u by omega]
          refine Or.inr (Or.inr ⟨by omega, ?_⟩)
          rintro ⟨Q', k', hf', hk', h2, h3⟩; obtain ⟨rfl, rfl⟩ := frame_unique hf0 hf'
          exact hpri ⟨hk', by omega, h3⟩
  · have h1 := hV t hat; rw [← heq, diag_diagonal] at h1
    refine adv (t + 1) (by omega) (by omega) (by omega) (fun e he1 he2 => hr e he1 (by omega)) (fun e he1 he2 => ?_)
    rcases Nat.lt_or_ge e t with h | h
    · exact (hH e he1 h).mono (by omega)
    · rw [show e = t by omega]; refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      rintro ⟨Q', k', hf', -⟩; unfold IsFrame at hf'; omega

/-- **Lemma 4 (return to the diagonal).** `B = 2^m`, `0 ≤ a < B`, `a ≤ v_a < B`,
    `a ≤ 56 ∨ v_a ≥ a + 16` ⇒ first exit from `[0, B)` is upward at clock `≤ B`. -/
theorem return_of_margin (m a : Nat) (v : Int) (ha : a < 2 ^ m)
    (hv : (a : Int) ≤ v) (hvB : v < (2 ^ m : Nat)) (hmargin : a ≤ 56 ∨ (a : Int) + 16 ≤ v) :
    ∃ n, a + n ≤ 2 ^ m ∧ ((2 ^ m : Nat) : Int) ≤ diagRun a n v ∧
      ∀ j, j < n → 0 ≤ diagRun a j v ∧ diagRun a j v < (2 ^ m : Nat) := by
  let V : Nat → Int := fun t => diagRun a (t - a) v
  have hstep : ∀ s, a ≤ s → V (s + 1) = diagStep s (V s) := fun s hs => by
    show diagRun a (s + 1 - a) v = diagStep s (diagRun a (s - a) v)
    rw [show s + 1 - a = (s - a) + 1 by omega, diagRun_add, show a + (s - a) = s by omega]; rfl
  have h0 : V a = v := by show diagRun a (a - a) v = v; rw [Nat.sub_self]; rfl
  obtain ⟨c, h1, h2, h3, h4⟩ := return_core V m a hstep
    (fun Q haQ _ h63 => escape V a Q hstep (by rw [h0]; exact hmargin) haQ h63)
    (2 ^ m - a) a rfl (Nat.le_refl _) ha (by rw [h0]; exact hv) (by rw [h0]; exact hvB)
    (fun _ _ h2 => absurd h2 (by omega)) (fun e h1 h2 => by rw [show e = a by omega, h0]; omega)
  exact ⟨c - a, by omega, h3, fun j hj => by simpa [V, Nat.add_sub_cancel_left] using h4 (a + j) (by omega) (by omega)⟩

/-- Variant of Lemma 4 for `cap` (`k = 16, 17`): if `V` stays below `t + 16` and never reaches `2^m`,
    with no exception before `a`, then `V a < a` (cannot be a checkpoint). -/
theorem return_no_checkpoint (V : Nat → Int) (m a : Nat)
    (hV : ∀ s, a ≤ s → V (s + 1) = diagStep s (V s))
    (hesc : ∀ Q, a ≤ Q * 128 + 63 → Q * 128 + 63 < 2 ^ m →
      V (Q * 128 + 63) = ((Q * 128 + 64 : Nat) : Int) → EscapeAt V a Q)
    (ha : a < 2 ^ m) (hv : (a : Int) ≤ V a) (hvB : V a < ((2 ^ m : Nat) : Int))
    (hupper : ∀ c, a ≤ c → c ≤ 2 ^ m → V c < ((2 ^ m : Nat) : Int)) : False := by
  obtain ⟨c, h1, h2, h3, -⟩ := return_core V m a hV hesc (2 ^ m - a) a rfl (Nat.le_refl _) ha hv hvB
    (fun _ _ h2 => absurd h2 (by omega)) (fun e h1 h2 => by rw [show e = a by omega]; omega)
  have := hupper c h1 h2; omega

end Cand
end DR
