/-
  Digest 1 — Section 5: embedding the descent into the original A096303 orbits.
  Proves `two_intervals` (§5.1) and `third_interval` (§5.2), completely sorry-free.
-/
import Descent

namespace DR
namespace Cand

/-! ## Section 5 parameters -/

def kk (q : Nat) : Nat := Ktow q + 1
def hh (q : Nat) : Nat := 2 ^ kk q
def AA (q : Nat) : Nat := 2 ^ hh q
def cc (q : Nat) : Nat := AA q - hh q - 1
def aa (q : Nat) : Nat := 2 ^ (cc q - 1) - 1
def NN (q : Nat) : Nat := (4 * aa q + 1) * AA q ^ 2
def third (q : Nat) : Nat := NN q + 2 * AA q ^ 2

theorem hh_eq (q : Nat) : hh q = Ktow (q + 1) := rfl

def InBand (q x : Nat) : Prop :=
  third q ≤ x + hh q + 1 ∧ 5 * x ≤ 5 * (third q + hh q) + 9 * kk q

/-! ## Orbit & prefix digit-sum helpers -/

theorem onRiver_iter (x n : Nat) : OnRiver x (iter n x) :=
  ⟨n, rfl⟩

theorem iter_step (n x : Nat) : iter (n + 1) x = iter n (step x) := rfl

theorem iter_step_last (n x : Nat) : iter (n + 1) x = step (iter n x) := by
  exact iter_add n 1 x

theorem s2_pow_pred (m : Nat) : s2 (2 ^ m - 1) = m := by
  have := s2_compl m 0 (Nat.two_pow_pos m); rw [Nat.sub_zero, s2_zero, Nat.add_zero] at this; exact this

theorem embed_params (q : Nat) :
    1025 ≤ kk q ∧
    2 ^ 1025 ≤ hh q ∧
    10 * hh q + 20 < AA q ∧
    6 * kk q + 3 < hh q ∧
    (2 * hh q) ^ 3 + 1 < AA q ∧
    (2 * hh q) ^ 3 + 1 ≤ (8 * hh q) ^ 10 ∧
    (hh q + 1) * (2 ^ (6 * kk q + 3) + 2) < AA q - hh q ∧
    2 * kk q < hh q ∧
    1 + 2 * hh q ≤ cc q ∧
    2 ≤ cc q ∧
    2 ≤ hh q ∧
    hh q ^ 3 < AA q ∧
    2 ^ (6 * kk q + 3) < AA q := by
  have hk : 1025 ≤ kk q := by unfold kk; have := Ktow_ge q; omega
  have hh_ge : 2 ^ 1025 ≤ hh q := pow2_mono hk
  have h1025 : 20000 ≤ 2 ^ 1025 := by
    have := lin_le_pow_from 20 500 15 (by decide) (by decide) 1025 (by decide)
    omega
  have hlin_h : 10 * hh q + 20 < AA q := by
    have hlt := lin_le_pow_from 10 21 10 (by decide) (by decide) (hh q) (by omega)
    change 10 * hh q + 20 < 2 ^ hh q
    omega
  have h6k_lt : 7 * kk q + 6 < hh q := by
    have hlt := lin_le_pow_from 7 7 10 (by decide) (by decide) (kk q) (by omega)
    change 7 * kk q + 6 < 2 ^ kk q
    omega
  have h2k_lt : 2 * kk q < hh q := by omega
  have hh_pos : 2 ≤ hh q := by omega
  have h2h3 : (2 * hh q) ^ 3 + 1 < AA q := by
    have heq : 2 * hh q = 2 ^ (kk q + 1) := by unfold hh; rw [Nat.pow_succ]; omega
    rw [heq, ← Nat.pow_mul]
    have hle : 2 ^ ((kk q + 1) * 3 + 2) ≤ 2 ^ hh q := pow2_mono (by omega)
    have h4 : 2 ^ ((kk q + 1) * 3 + 2) = 2 ^ ((kk q + 1) * 3) * 4 := by
      rw [Nat.pow_add]
    have hpos : 0 < 2 ^ ((kk q + 1) * 3) := Nat.two_pow_pos ((kk q + 1) * 3)
    show 2 ^ ((kk q + 1) * 3) + 1 < 2 ^ hh q; omega
  have h2h3_10 : (2 * hh q) ^ 3 + 1 ≤ (8 * hh q) ^ 10 := by
    have h1 : (2 * hh q) ^ 3 ≤ (8 * hh q) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hpos : 1 ≤ (8 * hh q) ^ 3 := Nat.pow_le_pow_left (show 1 ≤ 8 * hh q by omega) 3
    have h2 : (8 * hh q) ^ 3 * 2 ≤ (8 * hh q) ^ 10 := by
      have h4 : (8 * hh q) ^ 4 ≤ (8 * hh q) ^ 10 :=
        Nat.pow_le_pow_right (show 1 ≤ 8 * hh q by omega) (show 4 ≤ 10 by decide)
      rw [Nat.pow_succ] at h4
      have hm := Nat.mul_le_mul_left ((8 * hh q) ^ 3) (show 2 ≤ 8 * hh q by omega)
      omega
    omega
  have hJ_bound : (hh q + 1) * (2 ^ (6 * kk q + 3) + 2) < AA q - hh q := by
    have h1 : hh q + 1 ≤ 2 ^ (kk q + 1) := by
      have : 2 ^ (kk q + 1) = 2 * hh q := by unfold hh; rw [Nat.pow_succ]; omega
      omega
    have h2 : 2 ^ (6 * kk q + 3) + 2 ≤ 2 ^ (6 * kk q + 4) := by
      have : 2 ^ (6 * kk q + 4) = 2 * 2 ^ (6 * kk q + 3) := by rw [Nat.pow_succ]; omega
      have := pow2_mono (show 1 ≤ 6 * kk q + 3 by omega)
      omega
    have hmul : (hh q + 1) * (2 ^ (6 * kk q + 3) + 2) ≤ 2 ^ (7 * kk q + 5) := by
      have := Nat.mul_le_mul h1 h2
      rw [← Nat.pow_add, show kk q + 1 + (6 * kk q + 4) = 7 * kk q + 5 by omega] at this
      exact this
    have hlt : 2 ^ (7 * kk q + 5) + hh q < AA q := by
      have h3 := pow2_mono (show 7 * kk q + 5 ≤ hh q - 1 by omega)
      have h4 : 2 ^ hh q = 2 * 2 ^ (hh q - 1) := pow2_pred (show 1 ≤ hh q by omega)
      have h5 : hh q < 2 ^ (hh q - 1) := by
        have hlin := lin_le_pow_from 1 2 10 (by decide) (by decide) (hh q - 1) (by omega)
        omega
      change 2 ^ (7 * kk q + 5) + hh q < 2 ^ hh q; omega
    omega
  have hc_ge : 1 + 2 * hh q ≤ cc q := by unfold cc; omega
  have hh3_lt : hh q ^ 3 < AA q := by
    have := Nat.pow_le_pow_left (show hh q ≤ 2 * hh q by omega) 3; omega
  have hJ_lt : 2 ^ (6 * kk q + 3) < AA q := by
    have h1 : 2 ^ (6 * kk q + 3) < 2 ^ (6 * kk q + 4) := by
      have hsucc : 2 ^ (6 * kk q + 4) = 2 ^ (6 * kk q + 3) * 2 := Nat.pow_succ 2 (6 * kk q + 3)
      have hpos : 0 < 2 ^ (6 * kk q + 3) := Nat.two_pow_pos (6 * kk q + 3)
      omega
    have h2 := pow2_mono (show 6 * kk q + 4 ≤ hh q by omega)
    exact Nat.lt_of_lt_of_le h1 h2
  exact ⟨hk, hh_ge, hlin_h, by omega, h2h3, h2h3_10, hJ_bound, h2k_lt, hc_ge, by omega, hh_pos, hh3_lt, hJ_lt⟩

theorem prefix_s2 (q : Nat) :
    s2 (4 * aa q + 1) = cc q ∧ s2 (4 * aa q + 2) = cc q ∧ s2 (4 * aa q + 3) = cc q + 1 := by
  have hc : 2 ≤ cc q := (embed_params q).2.2.2.2.2.2.2.2.2.1
  have hsa : s2 (aa q) = cc q - 1 := s2_pow_pred (cc q - 1)
  have h1 : s2 (4 * aa q + 1) = s2 (aa q) + 1 := by
    rw [show 4 * aa q + 1 = 2 * (2 * aa q) + 1 by omega, s2_odd, s2_even]
  have h2 : s2 (4 * aa q + 2) = s2 (aa q) + 1 := by
    rw [show 4 * aa q + 2 = 2 * (2 * aa q + 1) by omega, s2_even, s2_odd]
  have h3 : s2 (4 * aa q + 3) = s2 (aa q) + 2 := by
    rw [show 4 * aa q + 3 = 2 * (2 * aa q + 1) + 1 by omega, s2_odd, s2_odd]
  omega

/-- Starting from any `x ∈ [1, NN q]`, the orbit enters `NN q + [0, 2 * cc q]`. -/
theorem enter_first_interval (q x : Nat) (hx1 : 1 ≤ x) (hxN : x ≤ NN q) :
    ∃ n, NN q ≤ iter n x ∧ iter n x ≤ NN q + 2 * cc q := by
  have hp := embed_params q
  have hc_ge : 1 + 2 * hh q ≤ cc q := hp.2.2.2.2.2.2.2.2.1
  have hN_lt : NN q < 2 ^ (cc q + 1 + 2 * hh q) := by
    unfold NN
    have h4a : 4 * aa q + 1 < 2 ^ (cc q + 1) := by
      unfold aa
      have h1 : 2 ^ (cc q + 1) = 4 * 2 ^ (cc q - 1) := by
        have ha := pow2_pred (show 1 ≤ cc q + 1 by omega)
        have hb : 2 ^ cc q = 2 * 2 ^ (cc q - 1) := pow2_pred (by omega)
        rw [show cc q + 1 - 1 = cc q by omega] at ha; omega
      have := Nat.two_pow_pos (cc q - 1); omega
    have hA2 : AA q ^ 2 = 2 ^ (2 * hh q) := by
      unfold AA; rw [← Nat.pow_mul, Nat.mul_comm]
    rw [hA2, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right h4a (Nat.two_pow_pos (2 * hh q))
  have hfind : ∀ d m, NN q - m ≤ d → x ≤ m → m ≤ NN q →
      ∃ n, NN q ≤ iter n m ∧ iter n m ≤ NN q + 2 * cc q := by
    intro d; induction d with
    | zero =>
      intro m hd _ hm
      have : m = NN q := by omega
      subst this; exact ⟨0, Nat.le_refl _, by simp [iter]⟩
    | succ d ih =>
      intro m hd hxm hm
      by_cases hmeq : m = NN q
      · subst hmeq; exact ⟨0, Nat.le_refl _, by simp [iter]⟩
      · have hsm : s2 m ≤ 2 * cc q := by
          have := s2_le_of_lt_pow (cc q + 1 + 2 * hh q) m (by omega); omega
        have hnext : m < step m := by
          unfold step
          have hpos : 1 ≤ s2 m := by
            rcases Nat.eq_zero_or_pos (s2 m) with h0 | h1
            · exfalso
              have hm0 : ∀ n, 1 ≤ n → 1 ≤ s2 n := by
                intro n; induction n using Nat.strongRecOn with
                | ind n ihn =>
                  intro hn; rw [s2_eq n]
                  by_cases hodd : n % 2 = 1
                  · omega
                  · have := ihn (n / 2) (by omega) (by omega); omega
              have := hm0 m (by omega); omega
            · exact h1
          omega
        by_cases hge : NN q ≤ step m
        · exact ⟨1, hge, by simp only [iter, step] at *; omega⟩
        · obtain ⟨n, hn1, hn2⟩ := ih (step m) (by omega) (by omega) (by omega)
          exact ⟨n + 1, hn1, hn2⟩
  exact hfind (NN q - x) x (Nat.le_refl _) (Nat.le_refl _) hxN

/-! ## Interval shift identities (`rowplus`, `rowminus`, `relabel`) -/

/-- One step in an interval `[B, B + A²)` with `B = P * A²` and `s2 P = c = A - h - 1`. -/
theorem row_plus_step (P h : Nat) (q : Nat) (y : Int)
    (hc : s2 P = 2 ^ h - h - 1) (hq : q < 2 ^ h) (hy0 : 0 ≤ y) (hyA : y < ((2 ^ h : Nat) : Int))
    (hhl : h + 1 ≤ 2 ^ h) :
    let A := 2 ^ h
    let B := P * A ^ 2
    let y' := y + (s2 y.toNat : Int) + (s2 q : Int) - (h : Int) - 1
    ((step (B + q * A + y.toNat) : Nat) : Int) = (B : Int) + ((q + 1) * A : Nat) + y' ∧
    (A : Int) - 1 - y' = diagStep q ((A : Int) - 1 - y) ∧
    -((h + 1 : Nat) : Int) ≤ y' := by
  intro A B y'
  have hB_pow : B = P * 2 ^ (2 * h) := by
    change P * (2 ^ h) ^ 2 = _; rw [← Nat.pow_mul, Nat.mul_comm h 2]
  have hqy_lt : q * A + y.toNat < 2 ^ (2 * h) := by
    rw [show 2 ^ (2 * h) = A * A by change 2 ^ (2 * h) = 2 ^ h * 2 ^ h; rw [Nat.two_mul, Nat.pow_add]]
    have := Nat.mul_le_mul_right A (show q + 1 ≤ A by omega)
    rw [Nat.succ_mul] at this; omega
  have hsp1 : s2 (B + q * A + y.toNat) = s2 P + s2 (q * A + y.toNat) := by
    rw [Nat.add_assoc, hB_pow]; exact s2_prefix P (2 * h) (q * A + y.toNat) hqy_lt
  have hsp2 : s2 (q * A + y.toNat) = s2 q + s2 y.toNat := s2_prefix q h y.toNat (by omega)
  have hsc : s2 ((A : Int) - 1 - y).toNat + s2 y.toNat = h := by
    have := s2_compl h y.toNat (by omega)
    rw [show ((A : Int) - 1 - y).toNat = 2 ^ h - 1 - y.toNat by change _ = A - 1 - _; omega]; exact this
  have hq1 : (q + 1) * A = q * A + A := Nat.succ_mul q A
  refine ⟨?_, ?_, ?_⟩
  · unfold step; rw [hsp1, hsp2, hc, hq1]; omega
  · unfold diagStep; omega
  · omega

theorem row_minus_step (P h : Nat) (q : Nat) (y : Int)
    (hc : s2 P = 2 ^ h - h - 1) (hq1 : 1 ≤ q) (hq : q ≤ 2 ^ h)
    (hy_lo : -((2 ^ h : Nat) : Int) ≤ y) (hy_neg : y < 0) (hhl : h + 1 ≤ 2 ^ h) :
    let A := 2 ^ h
    let B := P * A ^ 2
    let v := -1 - y
    let x := B + (q - 1) * A + (A - 1 - v.toNat)
    let y' := y + (s2 (q - 1) : Int) - 1 - (s2 v.toNat : Int)
    (x : Int) = (B : Int) + (q * A : Nat) + y ∧
    ((step x : Nat) : Int) = (B : Int) + ((q + 1) * A : Nat) + y' ∧
    -1 - y' = diagStep (q - 1) v ∧
    y' ≤ (h : Int) := by
  intro A B v x y'
  have hv_lt : v.toNat < A := by omega
  have hB_pow : B = P * 2 ^ (2 * h) := by
    change P * (2 ^ h) ^ 2 = _; rw [← Nat.pow_mul, Nat.mul_comm h 2]
  have hqy_lt : (q - 1) * A + (A - 1 - v.toNat) < 2 ^ (2 * h) := by
    rw [show 2 ^ (2 * h) = A * A by change 2 ^ (2 * h) = 2 ^ h * 2 ^ h; rw [Nat.two_mul, Nat.pow_add]]
    have := Nat.mul_le_mul_right A (show q ≤ A by omega)
    have hqm : (q - 1) * A + A = q * A := by
      have hsm := Nat.succ_mul (q - 1) A
      have hsq : (q - 1).succ = q := by omega
      rw [hsq] at hsm; exact hsm.symm
    omega
  have hsp1 : s2 x = s2 P + s2 ((q - 1) * A + (A - 1 - v.toNat)) := by
    show s2 (B + (q - 1) * A + (A - 1 - v.toNat)) = _
    rw [Nat.add_assoc, hB_pow]; exact s2_prefix P (2 * h) _ hqy_lt
  have hsp2 : s2 ((q - 1) * A + (A - 1 - v.toNat)) = s2 (q - 1) + s2 (A - 1 - v.toNat) :=
    s2_prefix (q - 1) h _ (by omega)
  have hsc : s2 (A - 1 - v.toNat) + s2 v.toNat = h := s2_compl h v.toNat hv_lt
  have hsq : s2 (q - 1) ≤ h := s2_le_of_lt_pow h (q - 1) (by omega)
  have hqm : (q - 1) * A + A = q * A := by
    have hsm := Nat.succ_mul (q - 1) A
    have hsq : (q - 1).succ = q := by omega
    rw [hsq] at hsm; exact hsm.symm
  have hq1m : (q + 1) * A = q * A + A := Nat.succ_mul q A
  refine ⟨by omega, ?_, ?_, by omega⟩
  · unfold step; rw [hsp1, hsp2, hc]; omega
  · unfold diagStep; omega

/-! ## §5.1 Shared interval machinery (`pos_to_neg`, `late_to_end`, `two_intervals`) -/

private abbrev phys (B A q : Nat) (y : Int) : Nat := ((B : Int) + (q * A : Nat) + y).toNat

/-- In an interval `[B, B + A²)` with `s2 P = cc q`, starting at row `q1 < A` with
    `0 ≤ y1 ≤ h + 9k/5`, follow `row_plus_step` until either reaching row `A` with
    `0 ≤ yA ≤ h + 9k/5` or entering the negative branch at some row `q2 ∈ (q1, A]` with `0 ≤ v ≤ h`. -/
private theorem pos_to_neg (q P : Nat) (hP : s2 P = cc q) :
    let h := hh q
    let k := kk q
    let A := AA q
    let B := P * A ^ 2
    ∀ q1 (y1 : Int), q1 < A → 0 ≤ y1 → y1 ≤ (h : Int) →
      (∃ yA, OnRiver (phys B A q1 y1) (phys B A A yA) ∧
        0 ≤ yA ∧ yA ≤ (h : Int) + ((9 * k / 5 : Nat) : Int)) ∨
      (∃ (q2 : Nat) (v2 : Int), q1 < q2 ∧ q2 ≤ A ∧ 0 ≤ v2 ∧ v2 ≤ (h : Int) ∧
        OnRiver (phys B A q1 y1) (phys B A q2 (-1 - v2))) := by
  intro h k A B q1 y1 hq1 hy0 hyhi
  have ⟨hk_ge, _, hlin_h, _, _, _, _, h2k_lt, _, _, hh_pos, _, _⟩ := embed_params q
  have hA_eq : A = 2 ^ h := rfl
  have hh_eq : h = 2 ^ k := rfl
  have hlin_h' : 10 * h + 20 < A := hlin_h
  have h2k_lt' : 2 * k < h := h2k_lt
  have hhl : h + 1 ≤ A := by omega
  have hspec1 : RevBound 1 k (9 * k / 5) := (special q).1
  have hstep_pos : ∀ r (y : Int), r < A → 0 ≤ y → y < (A : Int) →
      let y' := y + (s2 y.toNat : Int) - 1 - (s2 (A - 1 - r) : Int)
      step (phys B A r y) = phys B A (r + 1) y' ∧ -((h + 1 : Nat) : Int) ≤ y' := by
    intro r y hr h0 hA
    have hrm := row_plus_step P h r y hP (by rw [← hA_eq]; exact hr) h0 (by rw [← hA_eq]; exact hA) (by rw [← hA_eq]; exact hhl)
    have hsc : s2 (A - 1 - r) + s2 r = h := s2_compl h r (by rw [← hA_eq]; exact hr)
    have heq : y + (s2 y.toNat : Int) + (s2 r : Int) - (h : Int) - 1 =
        y + (s2 y.toNat : Int) - 1 - (s2 (A - 1 - r) : Int) := by omega
    have hx : phys B A r y = B + r * A + y.toNat := by unfold phys; omega
    constructor
    · rw [hx]; have h1 := hrm.1
      change ((step (B + r * A + y.toNat) : Nat) : Int) = (B : Int) + ((r + 1) * A : Nat) + _ at h1
      rw [heq] at h1; unfold phys; omega
    · rw [← heq]; exact hrm.2.2
  let yseq : Nat → Int := fun n =>
    Nat.rec y1 (fun j prev =>
      if 0 ≤ prev ∧ prev < (A : Int) ∧ q1 + j < A then
        prev + (s2 prev.toNat : Int) - 1 - (s2 (A - 1 - (q1 + j)) : Int)
      else prev) n
  let Y : Nat → Nat := fun n => max k (yseq n - (h : Int)).toNat
  have hsim : ∀ n, n ≤ A - q1 →
      (∀ j, j < n → 0 ≤ yseq j) →
      iter n (phys B A q1 y1) = phys B A (q1 + n) (yseq n) ∧
      -((h + 1 : Nat) : Int) ≤ yseq n ∧
      yseq n ≤ (h : Int) + ((9 * k / 5 : Nat) : Int) := by
    have hrun : ∀ n, n ≤ A - q1 → (∀ j, j < n → 0 ≤ yseq j) →
        Y n ≤ runW 1 k h (A - (A - q1) + n) k ∧
        yseq n ≤ (h : Int) + ((9 * k / 5 : Nat) : Int) ∧
        iter n (phys B A q1 y1) = phys B A (q1 + n) (yseq n) ∧
        -((h + 1 : Nat) : Int) ≤ yseq n := by
      intro n; induction n with
      | zero =>
        intro _ _
        have h0 : Y 0 ≤ k := by
          have : yseq 0 = y1 := rfl
          change max k (yseq 0 - (h : Int)).toNat ≤ k; rw [this]; omega
        have hr := Nat.le_trans h0 (runW_ge 1 k h (A - (A - q1)) k (Nat.le_refl _))
        exact ⟨hr, by change y1 ≤ _; omega, by change phys B A q1 y1 = phys B A (q1 + 0) y1; rw [Nat.add_zero],
          by change -((h + 1 : Nat) : Int) ≤ y1; omega⟩
      | succ n ih =>
        intro hn hpos
        obtain ⟨hrun_n, hhi_n, horb_n, _⟩ := ih (by omega) (fun j hj => hpos j (by omega))
        have hpos_n : 0 ≤ yseq n := hpos n (by omega)
        have hlt_n : yseq n < (A : Int) := by omega
        have hact : 0 ≤ yseq n ∧ yseq n < (A : Int) ∧ q1 + n < A := ⟨hpos_n, hlt_n, by omega⟩
        have heq : yseq (n + 1) = yseq n + (s2 (yseq n).toNat : Int) - 1 - (s2 (A - 1 - (q1 + n)) : Int) := by
          show (if _ then _ else _) = _; rw [if_pos hact]
        have hst := hstep_pos (q1 + n) (yseq n) (by omega) hpos_n hlt_n
        have hY_next : Y (n + 1) ≤ runW 1 k h (A - (A - q1) + (n + 1)) k := by
          rw [show A - (A - q1) + (n + 1) = (A - (A - q1) + n) + 1 by omega, runW_step_at,
              show 2 ^ h - 1 - (A - (A - q1) + n) = A - 1 - (q1 + n) by rw [← hA_eq]; omega]
          refine Nat.le_trans ?_ (cmpStep_mono (Int.le_refl 1) (Nat.le_refl k) hrun_n)
          change max k (yseq (n + 1) - (h : Int)).toNat ≤
            (max (k : Int) ((G (Y n) : Int) + 1 - (s2 (A - 1 - (q1 + n)) : Int))).toNat
          rw [heq]
          rcases Classical.em (yseq n < (h : Int)) with hlt | hge
          · have hs_le : s2 (yseq n).toNat ≤ k := s2_le_of_lt_pow k (yseq n).toNat (by
              have : (yseq n).toNat < h := by omega
              rw [← hh_eq]; exact this)
            omega
          · let x := (yseq n - (h : Int)).toNat
            have hx_lt : x < h := by omega
            have hs_eq : s2 (yseq n).toNat = 1 + s2 x := by
              rw [show (yseq n).toNat = 2 ^ k + x by
                have : (yseq n).toNat = h + x := by omega
                rw [this, hh_eq]]
              exact s2_add_pow k x (by rw [← hh_eq]; exact hx_lt)
            have hG : x + s2 x ≤ G x := by
              have := step_le_G (Nat.le_refl x); unfold step at this; exact this
            have hGm := G_mono (show x ≤ Y n by change x ≤ max k x; omega)
            rw [hs_eq]; omega
        have hYb := Nat.le_trans hY_next (hspec1 h _ (by rw [← hA_eq]; omega))
        refine ⟨hY_next, by change max k (yseq (n + 1) - (h : Int)).toNat ≤ _ at hYb; omega, ?_, by rw [heq]; exact hst.2⟩
        rw [iter_step_last, horb_n, hst.1, heq, show q1 + n + 1 = q1 + (n + 1) by omega]
    intro n hn hpos; obtain ⟨_, h1, h2, h3⟩ := hrun n hn hpos; exact ⟨h2, h3, h1⟩
  have hfind : ∀ d m, A - q1 - m ≤ d → m ≤ A - q1 → (∀ j, j < m → 0 ≤ yseq j) →
      (∃ yA, OnRiver (phys B A q1 y1) (phys B A A yA) ∧
        0 ≤ yA ∧ yA ≤ (h : Int) + ((9 * k / 5 : Nat) : Int)) ∨
      (∃ (q2 : Nat) (v2 : Int), q1 < q2 ∧ q2 ≤ A ∧ 0 ≤ v2 ∧ v2 ≤ (h : Int) ∧
        OnRiver (phys B A q1 y1) (phys B A q2 (-1 - v2))) := by
    intro d; induction d with
    | zero =>
      intro m hd hm hpre
      have hmeq : m = A - q1 := by omega
      subst hmeq
      obtain ⟨horb, hlo, hhi⟩ := hsim (A - q1) (Nat.le_refl _) hpre
      rw [show q1 + (A - q1) = A by omega] at horb
      rcases Classical.em (yseq (A - q1) < 0) with hyneg | hynon
      · apply Or.inr
        refine ⟨A, -1 - yseq (A - q1), by omega, Nat.le_refl _, by omega, by omega, ?_⟩
        rw [show -1 - (-1 - yseq (A - q1)) = yseq (A - q1) by omega, ← horb]
        exact onRiver_iter _ _
      · exact Or.inl ⟨yseq (A - q1), by rw [← horb]; exact onRiver_iter _ _, by omega, hhi⟩
    | succ d ih =>
      intro m hd hm hpre
      by_cases hmeq : m = A - q1
      · subst hmeq
        obtain ⟨horb, hlo, hhi⟩ := hsim (A - q1) (Nat.le_refl _) hpre
        rw [show q1 + (A - q1) = A by omega] at horb
        rcases Classical.em (yseq (A - q1) < 0) with hyneg | hynon
        · apply Or.inr
          refine ⟨A, -1 - yseq (A - q1), by omega, Nat.le_refl _, by omega, by omega, ?_⟩
          rw [show -1 - (-1 - yseq (A - q1)) = yseq (A - q1) by omega, ← horb]
          exact onRiver_iter _ _
        · exact Or.inl ⟨yseq (A - q1), by rw [← horb]; exact onRiver_iter _ _, by omega, hhi⟩
      · rcases Classical.em (yseq m < 0) with hyneg | hynon
        · obtain ⟨horb, hlo, _⟩ := hsim m (by omega) hpre
          have hpos_m : 1 ≤ m := by
            cases m with
            | zero => change y1 < 0 at hyneg; omega
            | succ _ => omega
          apply Or.inr
          refine ⟨q1 + m, -1 - yseq m, by omega, by omega, by omega, by omega, ?_⟩
          rw [show -1 - (-1 - yseq m) = yseq m by omega, ← horb]
          exact onRiver_iter _ _
        · exact ih (m + 1) (by omega) (by omega) (fun j hj => by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
            · exact hpre j h
            · subst h; omega)
  exact hfind (A - q1) 0 (Nat.le_refl _) (Nat.zero_le _) (fun _ hj => absurd hj (Nat.not_lt_zero _))

/-- In an interval `[B, B + A²)` with `s2 P = cc q`, run `row_minus_step` from a late
    negative state `(q1, -1 - v1)` with `2^(6k+3) ≤ q1 - 1`, `q1 ≤ A`, `0 ≤ v1 ≤ h`.
    Either exits to `y' ≥ 0` (`0 ≤ y' ≤ h`) at some row `q2 ∈ (q1, A]`, or reaches
    row `A` (`i = A - 1`) with `0 ≤ vA ≤ h`. -/
private theorem neg_late_run (q P : Nat) (hP : s2 P = cc q) :
    let h := hh q
    let A := AA q
    let B := P * A ^ 2
    ∀ q1 (v1 : Int), 1 ≤ q1 → q1 ≤ A → 2 ^ (6 * kk q + 3) ≤ q1 - 1 → 0 ≤ v1 → v1 ≤ (h : Int) →
      (∃ (q2 : Nat) (y2 : Int), q1 < q2 ∧ q2 ≤ A ∧ 0 ≤ y2 ∧ y2 ≤ (h : Int) ∧
        OnRiver (phys B A q1 (-1 - v1)) (phys B A q2 y2)) ∨
      (∃ vA : Int, 0 ≤ vA ∧ vA ≤ (h : Int) ∧
        OnRiver (phys B A q1 (-1 - v1)) (phys B A A (-1 - vA))) := by
  intro h A B q1 v1 hq1 hqA hJ hv0 hvh
  have ⟨hk_ge, _, hlin_h, _, _, _, _, _, _, _, hh_pos, hh3_lt, _⟩ := embed_params q
  have hA_eq : A = 2 ^ h := rfl
  have hlin_h' : 10 * h + 20 < A := hlin_h
  have hh3_lt' : h ^ 3 < A := hh3_lt
  have hhl : h + 1 ≤ A := by omega
  have hneg_step : ∀ r (v : Int), r < A → 0 ≤ v → v < (A : Int) →
      step (phys B A (r + 1) (-1 - v)) = phys B A (r + 2) (-1 - diagStep r v) ∧
      -1 - diagStep r v ≤ (h : Int) := by
    intro r v hr h0 hA
    have hrm := row_minus_step P h (r + 1) (-1 - v) hP (by omega) (by rw [← hA_eq]; omega)
      (by rw [← hA_eq]; omega) (by omega) (by rw [← hA_eq]; exact hhl)
    rw [show -1 - (-1 - v) = v by omega, show r + 1 - 1 = r by omega] at hrm
    have hx : (B + r * A + (A - 1 - v.toNat)) = phys B A (r + 1) (-1 - v) := by
      have h1 := hrm.1
      change ((B + r * A + (A - 1 - v.toNat) : Nat) : Int) = (B : Int) + ((r + 1) * A : Nat) + (-1 - v) at h1
      unfold phys; omega
    constructor
    · rw [← hx]; have h2 := hrm.2.1; have h3 := hrm.2.2.1
      change ((step (B + r * A + (A - 1 - v.toNat)) : Nat) : Int) = (B : Int) + ((r + 2) * A : Nat) + _ at h2
      unfold phys; omega
    · rw [← hrm.2.2.1]; have := hrm.2.2.2; omega
  have hblock : ∀ j t0 (v0 : Int), 6 * kk q + 3 ≤ j → j < h → t0 < 2 ^ j →
      0 ≤ v0 → v0 ≤ (h : Int) →
      let lim := if j + 1 < h then 2 ^ (j + 1) else A - 1
      (∃ (q2 : Nat) (y2 : Int), 2 ^ j + t0 + 1 < q2 ∧ q2 ≤ A ∧ 0 ≤ y2 ∧ y2 ≤ (h : Int) ∧
        OnRiver (phys B A (2 ^ j + t0 + 1) (-1 - v0)) (phys B A q2 y2)) ∨
      (∃ v_end : Int, 0 ≤ v_end ∧ v_end ≤ (h : Int) ∧
        OnRiver (phys B A (2 ^ j + t0 + 1) (-1 - v0)) (phys B A (lim + 1) (-1 - v_end))) := by
    intro j t0 v0 hj1 hj2 ht0 hv0' hvh' lim
    let vs : Nat → Int := fun s => diagRun (2 ^ j + t0) s v0
    have hlim_eq : lim ≤ 2 ^ (j + 1) ∧ lim ≤ A - 1 ∧ t0 + (lim - (2 ^ j + t0)) ≤ 2 ^ j := by
      by_cases hlt : j + 1 < h
      · have hleA : 2 ^ (j + 1) ≤ A - 1 := by
          have h1 := pow2_mono (show j + 1 ≤ h - 1 by omega)
          have h2 := pow2_pred (show 1 ≤ h by omega)
          rw [hA_eq]; omega
        have hpsj : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
        have hlim_v : lim = 2 ^ (j + 1) := if_pos hlt
        refine ⟨by rw [hlim_v]; exact Nat.le_refl _, by rw [hlim_v]; exact hleA, by rw [hlim_v]; omega⟩
      · have hjeq : j = h - 1 := by omega
        have h2j : 2 ^ (j + 1) = A := by rw [show j + 1 = h by omega]; rfl
        have hpsj : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
        have hlim_v : lim = A - 1 := if_neg hlt
        refine ⟨by rw [hlim_v]; omega, by rw [hlim_v]; exact Nat.le_refl _, by rw [hlim_v]; omega⟩
    have hbound_s : ∀ s, s ≤ lim - (2 ^ j + t0) →
        (∀ m, m < s → 0 ≤ vs m) →
        iter s (phys B A (2 ^ j + t0 + 1) (-1 - v0)) = phys B A (2 ^ j + t0 + s + 1) (-1 - vs s) ∧
        vs s ≤ ((ascRun h (t0 + s) : Nat) : Int) ∧
        vs s ≤ ((h ^ 3 : Nat) : Int) := by
      intro s; induction s with
      | zero =>
        intro _ _
        have h0 : v0.toNat ≤ ascRun h t0 := Nat.le_trans (by omega) (ascRun_ge h t0)
        refine ⟨by change phys B A (2 ^ j + t0 + 1) (-1 - v0) = phys B A (2 ^ j + t0 + 0 + 1) (-1 - v0); rw [Nat.add_zero],
          by change v0 ≤ _; rw [Nat.add_zero]; omega,
          by change v0 ≤ _; have h0' := asc (kk q) (by omega) t0; change ascRun h t0 ≤ h ^ 3 at h0'; omega⟩
      | succ s ih =>
        intro hs hpre
        obtain ⟨horb, hle_a, hle_3⟩ := ih (by omega) (fun m hm => hpre m (by omega))
        have hpos_s : 0 ≤ vs s := hpre s (by omega)
        have hlt_s : vs s < (A : Int) := by omega
        have hds := hneg_step (2 ^ j + t0 + s) (vs s) (by omega) hpos_s hlt_s
        have hvs_eq : vs (s + 1) = diagStep (2 ^ j + t0 + s) (vs s) := by
          change diagRun (2 ^ j + t0) (s + 1) v0 = _; rw [diagRun_add]; rfl
        have hst_eq : s2 (2 ^ j + t0 + s) = 1 + s2 (t0 + s) := by
          rw [Nat.add_assoc]; exact s2_add_pow j (t0 + s) (by omega)
        have hG : (vs s).toNat + s2 (vs s).toNat ≤ G (vs s).toNat := by
          have := step_le_G (Nat.le_refl (vs s).toNat); unfold step at this; exact this
        have hGm := G_mono (show (vs s).toNat ≤ ascRun h (t0 + s) by omega)
        have hnext_a : vs (s + 1) ≤ ((ascRun h (t0 + (s + 1)) : Nat) : Int) := by
          rw [hvs_eq]; unfold diagStep; rw [hst_eq, show t0 + (s + 1) = (t0 + s) + 1 by omega]
          simp only [ascRun]; omega
        refine ⟨by rw [iter_step_last, horb, hds.1, hvs_eq, show 2 ^ j + t0 + s + 2 = 2 ^ j + t0 + (s + 1) + 1 by omega],
          hnext_a, by
            have h0' := asc (kk q) (by omega) (t0 + (s + 1))
            change ascRun h (t0 + (s + 1)) ≤ h ^ 3 at h0'; omega⟩
    have hfind : ∀ d m, lim - (2 ^ j + t0) - m ≤ d → m ≤ lim - (2 ^ j + t0) → (∀ i, i < m → 0 ≤ vs i) →
        (∃ (q2 : Nat) (y2 : Int), 2 ^ j + t0 + 1 < q2 ∧ q2 ≤ A ∧ 0 ≤ y2 ∧ y2 ≤ (h : Int) ∧
          OnRiver (phys B A (2 ^ j + t0 + 1) (-1 - v0)) (phys B A q2 y2)) ∨
        (∃ v_end : Int, 0 ≤ v_end ∧ v_end ≤ (h : Int) ∧
          OnRiver (phys B A (2 ^ j + t0 + 1) (-1 - v0)) (phys B A (lim + 1) (-1 - v_end))) := by
      intro d; induction d with
      | zero =>
        intro m hd hm hpre
        have hmeq : m = lim - (2 ^ j + t0) := by omega
        subst hmeq
        obtain ⟨horb, hle_a, _⟩ := hbound_s (lim - (2 ^ j + t0)) (Nat.le_refl _) hpre
        rw [show 2 ^ j + t0 + (lim - (2 ^ j + t0)) = lim by
          have : 2 ^ j + t0 ≤ lim := by
            by_cases hlt : j + 1 < h
            · have : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
              change 2 ^ j + t0 ≤ if j + 1 < h then 2 ^ (j + 1) else A - 1; rw [if_pos hlt]; omega
            · have h2j : 2 ^ (j + 1) = A := by rw [show j + 1 = h by omega]; rfl
              have : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
              change 2 ^ j + t0 ≤ if j + 1 < h then 2 ^ (j + 1) else A - 1; rw [if_neg hlt]; omega
          omega] at horb
        by_cases hneg : vs (lim - (2 ^ j + t0)) < 0
        · have hpos_m : 1 ≤ lim - (2 ^ j + t0) := by
            rcases Nat.eq_zero_or_pos (lim - (2 ^ j + t0)) with h0 | h1
            · rw [h0] at hneg; change v0 < 0 at hneg; omega
            · exact h1
          have hprev := hbound_s (lim - (2 ^ j + t0) - 1) (by omega) (fun i hi => hpre i (by omega))
          have hds := hneg_step (lim - 1) (vs (lim - (2 ^ j + t0) - 1)) (by omega) (hpre _ (by omega)) (by omega)
          have hveq : vs (lim - (2 ^ j + t0)) = diagStep (lim - 1) (vs (lim - (2 ^ j + t0) - 1)) := by
            change diagRun _ _ _ = _
            have hme : lim - (2 ^ j + t0) = (lim - (2 ^ j + t0) - 1) + 1 := by omega
            conv => lhs; rw [hme]
            rw [diagRun_add]; change diagStep (2 ^ j + t0 + (lim - (2 ^ j + t0) - 1)) _ = _
            congr 1; omega
          exact Or.inl (Exists.intro (lim + 1) (Exists.intro (-1 - vs (lim - (2 ^ j + t0)))
            ⟨by omega, by omega, by omega, by rw [hveq]; exact hds.2,
              by rw [← horb]; exact onRiver_iter _ _⟩))
        · have hret := asc_ret_early (kk q) j (by omega) hj1
          have hle_h : vs (lim - (2 ^ j + t0)) ≤ (h : Int) := by
            by_cases hlt : j + 1 < h
            · have he : t0 + (lim - (2 ^ j + t0)) = 2 ^ j := by
                have hlim_v : lim = 2 ^ (j + 1) := if_pos hlt
                have hpsj : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
                omega
              rw [he] at hle_a; have hr := hret.2; change ascRun h (2 ^ j) = h at hr; rw [hr] at hle_a; exact hle_a
            · have he : t0 + (lim - (2 ^ j + t0)) = 2 ^ j - 1 := by
                have hlim_v : lim = A - 1 := if_neg hlt
                have h2j : 2 ^ (j + 1) = A := by rw [show j + 1 = h by omega]; rfl
                have hpsj : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
                omega
              rw [he] at hle_a; have hr := hret.1; change ascRun h (2 ^ j - 1) = h at hr; rw [hr] at hle_a; exact hle_a
          exact Or.inr ⟨vs (lim - (2 ^ j + t0)), by omega, hle_h,
            by rw [← horb]; exact onRiver_iter _ _⟩
      | succ d ih =>
        intro m hd hm hpre
        by_cases hmeq : m = lim - (2 ^ j + t0)
        · subst hmeq
          obtain ⟨horb, hle_a, _⟩ := hbound_s (lim - (2 ^ j + t0)) (Nat.le_refl _) hpre
          rw [show 2 ^ j + t0 + (lim - (2 ^ j + t0)) = lim by
            by_cases hlt : j + 1 < h
            · have : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
              have hlim_v : lim = 2 ^ (j + 1) := if_pos hlt; omega
            · have h2j : 2 ^ (j + 1) = A := by rw [show j + 1 = h by omega]; rfl
              have : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
              have hlim_v : lim = A - 1 := if_neg hlt; omega] at horb
          by_cases hneg : vs (lim - (2 ^ j + t0)) < 0
          · have hpos_m : 1 ≤ lim - (2 ^ j + t0) := by
              rcases Nat.eq_zero_or_pos (lim - (2 ^ j + t0)) with h0 | h1
              · rw [h0] at hneg; change v0 < 0 at hneg; omega
              · exact h1
            have hprev := hbound_s (lim - (2 ^ j + t0) - 1) (by omega) (fun i hi => hpre i (by omega))
            have hds := hneg_step (lim - 1) (vs (lim - (2 ^ j + t0) - 1)) (by omega) (hpre _ (by omega)) (by omega)
            have hveq : vs (lim - (2 ^ j + t0)) = diagStep (lim - 1) (vs (lim - (2 ^ j + t0) - 1)) := by
              change diagRun _ _ _ = _
              have hme : lim - (2 ^ j + t0) = (lim - (2 ^ j + t0) - 1) + 1 := by omega
              conv => lhs; rw [hme]
              rw [diagRun_add]; change diagStep (2 ^ j + t0 + (lim - (2 ^ j + t0) - 1)) _ = _
              congr 1; omega
            exact Or.inl ⟨lim + 1, -1 - vs (lim - (2 ^ j + t0)), by omega, by omega, by omega,
              by rw [hveq]; exact hds.2, by rw [← horb]; exact onRiver_iter _ _⟩
          · have hret := asc_ret_early (kk q) j (by omega) hj1
            have hle_h : vs (lim - (2 ^ j + t0)) ≤ (h : Int) := by
              by_cases hlt : j + 1 < h
              · have he : t0 + (lim - (2 ^ j + t0)) = 2 ^ j := by
                  have hlim_v : lim = 2 ^ (j + 1) := if_pos hlt
                  have hpsj : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
                  omega
                rw [he] at hle_a; have hr := hret.2; change ascRun h (2 ^ j) = h at hr; rw [hr] at hle_a; exact hle_a
              · have he : t0 + (lim - (2 ^ j + t0)) = 2 ^ j - 1 := by
                  have hlim_v : lim = A - 1 := if_neg hlt
                  have h2j : 2 ^ (j + 1) = A := by rw [show j + 1 = h by omega]; rfl
                  have hpsj : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
                  omega
                rw [he] at hle_a; have hr := hret.1; change ascRun h (2 ^ j - 1) = h at hr; rw [hr] at hle_a; exact hle_a
            exact Or.inr ⟨vs (lim - (2 ^ j + t0)), by omega, hle_h,
              by rw [← horb]; exact onRiver_iter _ _⟩
        · by_cases hneg : vs m < 0
          · have hpos_m : 1 ≤ m := by
              rcases Nat.eq_zero_or_pos m with h0 | h1
              · rw [h0] at hneg; change v0 < 0 at hneg; omega
              · exact h1
            obtain ⟨horb, _, _⟩ := hbound_s m (by omega) hpre
            obtain ⟨_, _, hle3_p⟩ := hbound_s (m - 1) (by omega) (fun i hi => hpre i (by omega))
            have hds := hneg_step (2 ^ j + t0 + (m - 1)) (vs (m - 1)) (by omega) (hpre _ (by omega)) (by omega)
            have hveq : vs m = diagStep (2 ^ j + t0 + (m - 1)) (vs (m - 1)) := by
              change diagRun _ _ _ = _
              conv => lhs; rw [show m = (m - 1) + 1 by omega]
              rw [diagRun_add]; rfl
            exact Or.inl ⟨2 ^ j + t0 + m + 1, -1 - vs m, by omega, by omega, by omega, by rw [hveq]; exact hds.2,
              by rw [← horb]; exact onRiver_iter _ _⟩
          · exact ih (m + 1) (by omega) (by omega) (fun i hi => by
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
              · exact hpre i h
              · subst h; omega)
    exact hfind (lim - (2 ^ j + t0)) 0 (Nat.le_refl _) (Nat.zero_le _) (fun _ hi => absurd hi (Nat.not_lt_zero _))
  -- Iterate `hblock` across dyadic blocks up to `j = h - 1`
  have hiter : ∀ j t0 (v0 : Int), 6 * kk q + 3 ≤ j → j < h → t0 < 2 ^ j →
      0 ≤ v0 → v0 ≤ (h : Int) →
      (∃ (q2 : Nat) (y2 : Int), 2 ^ j + t0 + 1 < q2 ∧ q2 ≤ A ∧ 0 ≤ y2 ∧ y2 ≤ (h : Int) ∧
        OnRiver (phys B A (2 ^ j + t0 + 1) (-1 - v0)) (phys B A q2 y2)) ∨
      (∃ vA : Int, 0 ≤ vA ∧ vA ≤ (h : Int) ∧
        OnRiver (phys B A (2 ^ j + t0 + 1) (-1 - v0)) (phys B A A (-1 - vA))) := by
    intro j; induction d : h - 1 - j generalizing j with
    | zero =>
      intro t0 v0 hj1 hj2 ht0 hv0' hvh'
      have hb := hblock j t0 v0 hj1 hj2 ht0 hv0' hvh'
      have hnot : ¬ j + 1 < h := by omega
      simp only [if_neg hnot, show A - 1 + 1 = A by omega] at hb
      exact hb
    | succ d ih =>
      intro t0 v0 hj1 hj2 ht0 hv0' hvh'
      have hb := hblock j t0 v0 hj1 hj2 ht0 hv0' hvh'
      have hlt : j + 1 < h := by omega
      simp only [if_pos hlt] at hb
      rcases hb with hex | ⟨ve, hve0, hveh, hre⟩
      · exact Or.inl hex
      · have hnext := ih (j + 1) (by omega) 0 ve (by omega) hlt (Nat.two_pow_pos _) hve0 hveh
        simp only [Nat.add_zero] at hnext
        rcases hnext with ⟨q2, y2, ha, hb', hc, hd, hre2⟩ | ⟨vA, ha, hb', hre2⟩
        · exact Or.inl ⟨q2, y2, by rw [Nat.pow_succ] at ha; omega, hb', hc, hd, onRiver_trans hre hre2⟩
        · exact Or.inr ⟨vA, ha, hb', onRiver_trans hre hre2⟩
  by_cases hq1A : q1 = A
  · subst hq1A; exact Or.inr ⟨v1, hv0, hvh, ⟨0, rfl⟩⟩
  · let j := Nat.log2 (q1 - 1)
    have hj_le : 2 ^ j ≤ q1 - 1 := Nat.log2_self_le (by have := Nat.two_pow_pos (6 * kk q + 3); omega)
    have hj_lt : q1 - 1 < 2 ^ (j + 1) := @Nat.lt_log2_self (q1 - 1)
    have hj_ge : 6 * kk q + 3 ≤ j := by
      rcases Nat.lt_or_ge j (6 * kk q + 3) with h' | h'
      · have := pow2_mono (show j + 1 ≤ 6 * kk q + 3 by omega); omega
      · exact h'
    have hj_lt_h : j < h := by
      rcases Nat.lt_or_ge j h with h' | h'
      · exact h'
      · have := pow2_mono h'; change A ≤ 2 ^ j at this; omega
    have hres := hiter j (q1 - 1 - 2 ^ j) v1 hj_ge hj_lt_h (by rw [Nat.pow_succ] at hj_lt; omega) hv0 hvh
    rw [show 2 ^ j + (q1 - 1 - 2 ^ j) + 1 = q1 by omega] at hres
    exact hres

/-- Combining `pos_to_neg` and `neg_late_run`: from any late state at `q1 ≤ A`
    with `2^(6k+3) ≤ q1 - 1` and either `0 ≤ y1 ≤ h + 9k/5` or `-h - 1 ≤ y1 < 0`,
    reach row `A` with `-h - 1 ≤ yA ≤ h + 9k/5`. -/
private theorem late_to_end (q P : Nat) (hP : s2 P = cc q) :
    let h := hh q
    let k := kk q
    let A := AA q
    let B := P * A ^ 2
    ∀ q1 (y1 : Int), q1 ≤ A → 2 ^ (6 * k + 3) ≤ q1 - 1 →
      -((h + 1 : Nat) : Int) ≤ y1 → y1 ≤ (h : Int) →
      ∃ yA : Int, OnRiver (phys B A q1 y1) (phys B A A yA) ∧
        -((h + 1 : Nat) : Int) ≤ yA ∧ yA ≤ (h : Int) + ((9 * k / 5 : Nat) : Int) := by
  intro h k A B
  have key : ∀ d q1 (y1 : Int), A - q1 ≤ d → q1 ≤ A → 2 ^ (6 * k + 3) ≤ q1 - 1 →
      -((h + 1 : Nat) : Int) ≤ y1 → y1 ≤ (h : Int) →
      ∃ yA : Int, OnRiver (phys B A q1 y1) (phys B A A yA) ∧
        -((h + 1 : Nat) : Int) ≤ yA ∧ yA ≤ (h : Int) + ((9 * k / 5 : Nat) : Int) := by
    intro d; induction d with
    | zero =>
      intro q1 y1 hd hqA _ hlo hhi
      have : q1 = A := by omega
      subst this; exact ⟨y1, ⟨0, rfl⟩, hlo, by omega⟩
    | succ d ih =>
      intro q1 y1 hd hqA hJ hlo hhi
      by_cases hqeq : q1 = A
      · subst hqeq; exact ⟨y1, ⟨0, rfl⟩, hlo, by omega⟩
      · by_cases hy0 : 0 ≤ y1
        · rcases pos_to_neg q P hP q1 y1 (by omega) hy0 hhi with ⟨yA, hre, h0, h1⟩ | ⟨q2, v2, hlt, hle, h0, h1, hre⟩
          · exact ⟨yA, hre, by omega, h1⟩
          · obtain ⟨yA, hre2, hl, hh'⟩ := ih q2 (-1 - v2) (by omega) hle (by omega) (by omega) (by omega)
            exact ⟨yA, onRiver_trans hre hre2, hl, hh'⟩
        · have hq1_pos : 1 ≤ q1 := by have := Nat.two_pow_pos (6 * k + 3); omega
          rcases neg_late_run q P hP q1 (-1 - y1) hq1_pos hqA hJ (by omega) (by omega) with
            ⟨q2, y2, hlt, hle, h0, h1, hre⟩ | ⟨vA, h0, h1, hre⟩
          · rw [show -1 - (-1 - y1) = y1 by omega] at hre
            obtain ⟨yA, hre2, hl, hh'⟩ := ih q2 y2 (by omega) hle (by omega) (by omega) h1
            exact ⟨yA, onRiver_trans hre hre2, hl, hh'⟩
          · rw [show -1 - (-1 - y1) = y1 by omega] at hre
            exact ⟨-1 - vA, hre, by omega, by omega⟩
  exact fun q1 y1 hqA hJ hlo hhi => key (A - q1) q1 y1 (Nat.le_refl _) hqA hJ hlo hhi

/-- Run `row_minus_step` from `(q1, -1 - v1)` (`1 ≤ q1 ≤ A`, `0 ≤ v1 < A`) until first exit:
    either `y' ≥ 0` (`0 ≤ y' ≤ h`) at row `q2 ∈ (q1, A]`,
    or `relabel` (`v' ≥ A`, giving `0 ≤ v_new ≤ h`) at row `q2 ∈ [q1, A]` (with `q2 ≥ J + 1` if `v1 ≤ h`),
    or stay `0 ≤ v < A` through row `A` (`i = A - 1`, outputting `phys B A (A + 1) (-1 - v')` with `0 ≤ v' < A`). -/
private theorem neg_run_exit (q P : Nat) (hP : s2 P = cc q) :
    let h := hh q
    let A := AA q
    let B := P * A ^ 2
    ∀ q1 (v1 : Int), 1 ≤ q1 → q1 ≤ A → 0 ≤ v1 → v1 < (A : Int) →
      (∃ (q2 : Nat) (y2 : Int), q1 < q2 ∧ q2 ≤ A + 1 ∧ 0 ≤ y2 ∧ y2 ≤ (h : Int) ∧
        OnRiver (phys B A q1 (-1 - v1)) (phys B A q2 y2)) ∨
      (∃ (q2 : Nat) (vn : Int), q1 ≤ q2 ∧ q2 ≤ A ∧ 0 ≤ vn ∧ vn ≤ (h : Int) ∧
        ((v1 ≤ (h : Int)) → 2 ^ (6 * kk q + 3) ≤ q2 - 1) ∧
        OnRiver (phys B A q1 (-1 - v1)) (phys B A q2 (-1 - vn))) ∨
      (∃ v_out : Int, 0 ≤ v_out ∧ v_out < (A : Int) ∧
        (∀ j, q1 - 1 ≤ j → j ≤ A → 0 ≤ diagRun (q1 - 1) (j - (q1 - 1)) v1 ∧ diagRun (q1 - 1) (j - (q1 - 1)) v1 < (A : Int)) ∧
        v_out = diagRun (q1 - 1) (A - (q1 - 1)) v1 ∧
        OnRiver (phys B A q1 (-1 - v1)) (phys B A (A + 1) (-1 - v_out))) := by
  intro h A B q1 v1 hq1 hqA hv0 hvA
  have ⟨hk_ge, _, hlin_h, _, _, _, hJ_bound, _, _, _, hh_pos, _, hJ_lt⟩ := embed_params q
  have hA_eq : A = 2 ^ h := rfl
  have hlin_h' : 10 * h + 20 < A := hlin_h
  have hJ_bound' : (h + 1) * (2 ^ (6 * kk q + 3) + 2) < A - h := hJ_bound
  have hJ_lt' : 2 ^ (6 * kk q + 3) < A := hJ_lt
  have hhl : h + 1 ≤ A := by omega
  let vs : Nat → Int := fun s => diagRun (q1 - 1) s v1
  have hds_step : ∀ s, q1 - 1 + s < A → 0 ≤ vs s → vs s < (A : Int) →
      step (phys B A (q1 + s) (-1 - vs s)) = phys B A (q1 + s + 1) (-1 - vs (s + 1)) ∧
      vs (s + 1) ≤ vs s + (h : Int) + 1 ∧ -1 - vs (s + 1) ≤ (h : Int) := by
    intro s hs h0 hA
    have hrm := row_minus_step P h (q1 + s) (-1 - vs s) hP (by omega) (by rw [← hA_eq]; omega)
      (by rw [← hA_eq]; omega) (by omega) (by rw [← hA_eq]; exact hhl)
    rw [show -1 - (-1 - vs s) = vs s by omega, show q1 + s - 1 = q1 - 1 + s by omega] at hrm
    have hveq : vs (s + 1) = diagStep (q1 - 1 + s) (vs s) := by
      change diagRun (q1 - 1) (s + 1) v1 = _; rw [diagRun_add]; rfl
    have hx : B + (q1 - 1 + s) * A + (A - 1 - (vs s).toNat) = phys B A (q1 + s) (-1 - vs s) := by
      have h1 := hrm.1
      change ((B + (q1 - 1 + s) * A + (A - 1 - (vs s).toNat) : Nat) : Int) =
        (B : Int) + ((q1 + s) * A : Nat) + (-1 - vs s) at h1
      unfold phys; omega
    have hsv := s2_le_of_lt_pow h (vs s).toNat (by rw [← hA_eq]; omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [← hx]; have h2 := hrm.2.1; have h3 := hrm.2.2.1
      change ((step (B + (q1 - 1 + s) * A + (A - 1 - (vs s).toNat)) : Nat) : Int) =
        (B : Int) + ((q1 + s + 1) * A : Nat) + _ at h2
      unfold phys; omega
    · rw [hveq]; unfold diagStep; omega
    · rw [hveq, ← hrm.2.2.1]; have := hrm.2.2.2; omega
  have hgrow : ∀ s, q1 - 1 + s ≤ A → (∀ m, m < s → 0 ≤ vs m ∧ vs m < (A : Int)) →
      iter s (phys B A q1 (-1 - v1)) = phys B A (q1 + s) (-1 - vs s) ∧
      vs s ≤ v1 + ((h + 1) * s : Nat) := by
    intro s; induction s with
    | zero => intro _ _; simp [iter, vs, diagRun]
    | succ s ih =>
      intro hs hpre
      obtain ⟨horb, hle⟩ := ih (by omega) (fun m hm => hpre m (by omega))
      have hst := hds_step s (by omega) (hpre s (by omega)).1 (hpre s (by omega)).2
      have hm : (h + 1) * (s + 1) = (h + 1) * s + (h + 1) := Nat.mul_succ _ _
      refine ⟨by rw [iter_step_last, horb, hst.1, show q1 + s + 1 = q1 + (s + 1) by omega], by omega⟩
  have hfind : ∀ d m, A - (q1 - 1) - m ≤ d → m ≤ A - (q1 - 1) → (∀ i, i < m → 0 ≤ vs i ∧ vs i < (A : Int)) →
      (∃ (q2 : Nat) (y2 : Int), q1 < q2 ∧ q2 ≤ A + 1 ∧ 0 ≤ y2 ∧ y2 ≤ (h : Int) ∧
        OnRiver (phys B A q1 (-1 - v1)) (phys B A q2 y2)) ∨
      (∃ (q2 : Nat) (vn : Int), q1 ≤ q2 ∧ q2 ≤ A ∧ 0 ≤ vn ∧ vn ≤ (h : Int) ∧
        ((v1 ≤ (h : Int)) → 2 ^ (6 * kk q + 3) ≤ q2 - 1) ∧
        OnRiver (phys B A q1 (-1 - v1)) (phys B A q2 (-1 - vn))) ∨
      (∃ v_out : Int, 0 ≤ v_out ∧ v_out < (A : Int) ∧
        (∀ j, q1 - 1 ≤ j → j ≤ A → 0 ≤ diagRun (q1 - 1) (j - (q1 - 1)) v1 ∧ diagRun (q1 - 1) (j - (q1 - 1)) v1 < (A : Int)) ∧
        v_out = diagRun (q1 - 1) (A - (q1 - 1)) v1 ∧
        OnRiver (phys B A q1 (-1 - v1)) (phys B A (A + 1) (-1 - v_out))) := by
    intro d; induction d with
    | zero =>
      intro m hd hm hpre
      have hmeq : m = A - (q1 - 1) := by omega
      subst hmeq
      obtain ⟨horb, hle⟩ := hgrow (A - (q1 - 1)) (by omega) hpre
      rw [show q1 + (A - (q1 - 1)) = A + 1 by omega] at horb
      by_cases hneg : vs (A - (q1 - 1)) < 0
      · have hpos_m : 1 ≤ A - (q1 - 1) := by omega
        have hds := hds_step (A - (q1 - 1) - 1) (by omega) (hpre _ (by omega)).1 (hpre _ (by omega)).2
        have : A - (q1 - 1) - 1 + 1 = A - (q1 - 1) := by omega
        rw [this] at hds
        exact Or.inl (Exists.intro (A + 1) (Exists.intro (-1 - vs (A - (q1 - 1)))
          ⟨by omega, Nat.le_refl _, by omega, hds.2.2,
            by rw [← horb]; exact onRiver_iter _ _⟩))
      · by_cases hbig : (A : Int) ≤ vs (A - (q1 - 1))
        · have hvn_hi : vs (A - (q1 - 1)) - A ≤ (h : Int) := by
            have hds := hds_step (A - (q1 - 1) - 1) (by omega) (hpre _ (by omega)).1 (hpre _ (by omega)).2
            have : A - (q1 - 1) - 1 + 1 = A - (q1 - 1) := by omega
            rw [this] at hds; have := (hpre (A - (q1 - 1) - 1) (by omega)).2; omega
          have hrelabel : phys B A (A + 1) (-1 - vs (A - (q1 - 1))) = phys B A A (-1 - (vs (A - (q1 - 1)) - A)) := by
            unfold phys; rw [Nat.succ_mul]; omega
          have hJ_ok : v1 ≤ (h : Int) → 2 ^ (6 * kk q + 3) ≤ A - 1 := fun _ => by omega
          exact Or.inr (Or.inl (Exists.intro A (Exists.intro (vs (A - (q1 - 1)) - A)
            ⟨hqA, Nat.le_refl _, by omega, hvn_hi, hJ_ok,
              by rw [← hrelabel, ← horb]; exact onRiver_iter _ _⟩)))
        · exact Or.inr (Or.inr ⟨vs (A - (q1 - 1)), by omega, by omega,
            fun j hj1 hj2 => by
              rcases Nat.lt_or_eq_of_le hj2 with h' | h'
              · exact hpre (j - (q1 - 1)) (by omega)
              · subst h'; change 0 ≤ vs (A - (q1 - 1)) ∧ vs (A - (q1 - 1)) < (A : Int); omega,
            rfl, by rw [← horb]; exact onRiver_iter _ _⟩)
    | succ d ih =>
      intro m hd hm hpre
      by_cases hmeq : m = A - (q1 - 1)
      · subst hmeq
        obtain ⟨horb, hle⟩ := hgrow (A - (q1 - 1)) (by omega) hpre
        rw [show q1 + (A - (q1 - 1)) = A + 1 by omega] at horb
        by_cases hneg : vs (A - (q1 - 1)) < 0
        · have hpos_m : 1 ≤ A - (q1 - 1) := by omega
          have hds := hds_step (A - (q1 - 1) - 1) (by omega) (hpre _ (by omega)).1 (hpre _ (by omega)).2
          have : A - (q1 - 1) - 1 + 1 = A - (q1 - 1) := by omega
          rw [this] at hds
          exact Or.inl ⟨A + 1, -1 - vs (A - (q1 - 1)), by omega, Nat.le_refl _, by omega, hds.2.2,
            by rw [← horb]; exact onRiver_iter _ _⟩
        · by_cases hbig : (A : Int) ≤ vs (A - (q1 - 1))
          · have hvn_hi : vs (A - (q1 - 1)) - A ≤ (h : Int) := by
              have hds := hds_step (A - (q1 - 1) - 1) (by omega) (hpre _ (by omega)).1 (hpre _ (by omega)).2
              have : A - (q1 - 1) - 1 + 1 = A - (q1 - 1) := by omega
              rw [this] at hds; have := (hpre (A - (q1 - 1) - 1) (by omega)).2; omega
            have hrelabel : phys B A (A + 1) (-1 - vs (A - (q1 - 1))) = phys B A A (-1 - (vs (A - (q1 - 1)) - A)) := by
              unfold phys; rw [Nat.succ_mul]; omega
            have hJ_ok : v1 ≤ (h : Int) → 2 ^ (6 * kk q + 3) ≤ A - 1 := fun _ => by omega
            exact Or.inr (Or.inl ⟨A, vs (A - (q1 - 1)) - A, hqA, Nat.le_refl _, by omega, hvn_hi, hJ_ok,
              by rw [← hrelabel, ← horb]; exact onRiver_iter _ _⟩)
          · exact Or.inr (Or.inr ⟨vs (A - (q1 - 1)), by omega, by omega,
              fun j hj1 hj2 => by
                rcases Nat.lt_or_eq_of_le hj2 with h' | h'
                · exact hpre (j - (q1 - 1)) (by omega)
                · subst h'; change 0 ≤ vs (A - (q1 - 1)) ∧ vs (A - (q1 - 1)) < (A : Int); omega,
              rfl, by rw [← horb]; exact onRiver_iter _ _⟩)
      · by_cases hneg : vs m < 0
        · have hpos_m : 1 ≤ m := by
            rcases Nat.eq_zero_or_pos m with h0 | h1
            · rw [h0] at hneg; change v1 < 0 at hneg; omega
            · exact h1
          obtain ⟨horb, _⟩ := hgrow m (by omega) hpre
          have hds := hds_step (m - 1) (by omega) (hpre _ (by omega)).1 (hpre _ (by omega)).2
          rw [show m - 1 + 1 = m by omega] at hds
          exact Or.inl ⟨q1 + m, -1 - vs m, by omega, by omega, by omega, hds.2.2,
            by rw [← horb]; exact onRiver_iter _ _⟩
        · by_cases hbig : (A : Int) ≤ vs m
          · have hpos_m : 1 ≤ m := by
              rcases Nat.eq_zero_or_pos m with h0 | h1
              · rw [h0] at hbig; change (A : Int) ≤ v1 at hbig; omega
              · exact h1
            obtain ⟨horb, hle⟩ := hgrow m (by omega) hpre
            have hds := hds_step (m - 1) (by omega) (hpre _ (by omega)).1 (hpre _ (by omega)).2
            rw [show m - 1 + 1 = m by omega] at hds
            have hvn_hi : vs m - A ≤ (h : Int) := by
              have := (hpre (m - 1) (by omega)).2; omega
            have hrelabel : phys B A (q1 + m) (-1 - vs m) = phys B A (q1 + m - 1) (-1 - (vs m - A)) := by
              unfold phys
              have hsm : (q1 + m - 1) * A + A = (q1 + m) * A := by
                have h1 := Nat.succ_mul (q1 + m - 1) A
                rw [show (q1 + m - 1).succ = q1 + m by omega] at h1; exact h1.symm
              omega
            have hJ_ok : v1 ≤ (h : Int) → 2 ^ (6 * kk q + 3) ≤ q1 + m - 1 - 1 := fun hv1 => by
              rcases Nat.lt_or_ge (q1 + m - 1 - 1) (2 ^ (6 * kk q + 3)) with hlt | hge
              · have := Nat.mul_le_mul_left (h + 1) (show m ≤ 2 ^ (6 * kk q + 3) + 2 by omega)
                omega
              · exact hge
            exact Or.inr (Or.inl ⟨q1 + m - 1, vs m - A, by omega, by omega, by omega, hvn_hi, hJ_ok,
              by rw [← hrelabel, ← horb]; exact onRiver_iter _ _⟩)
          · exact ih (m + 1) (by omega) (by omega) (fun i hi => by
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h' | h'
              · exact hpre i h'
              · subst h'; exact ⟨by omega, by omega⟩)
  exact hfind (A - (q1 - 1)) 0 (Nat.le_refl _) (Nat.zero_le _) (fun _ hi => absurd hi (Nat.not_lt_zero _))

/-- Apply `return_diag` to `row_plus_step` from `(q0, y0)` with `0 ≤ y0 < A` and margin
    `q0 ≤ 56 ∨ q0 + 16 ≤ A - 1 - y0`, yielding a first negative row `q1 ∈ (q0, A]` with `0 ≤ v1 ≤ h`. -/
private theorem pos_return_to_neg (q P : Nat) (hP : s2 P = cc q) :
    let h := hh q
    let A := AA q
    let B := P * A ^ 2
    ∀ q0 (y0 : Int), q0 < A → 0 ≤ y0 → y0 < (A : Int) →
      (q0 : Int) ≤ (A : Int) - 1 - y0 →
      (q0 ≤ 56 ∨ (q0 : Int) + 16 ≤ (A : Int) - 1 - y0) →
      ∃ (q1 : Nat) (v1 : Int), q0 < q1 ∧ q1 ≤ A ∧ 0 ≤ v1 ∧ v1 ≤ (h : Int) ∧
        y0 + 1 ≤ ((h + 1) * (q1 - q0) : Nat) ∧
        OnRiver (phys B A q0 y0) (phys B A q1 (-1 - v1)) := by
  intro h A B q0 y0 hq0 hy0 hyA hv0_ge hmg
  have ⟨hk_ge, _, hlin_h, _, _, _, _, _, _, _, hh_pos, _, _⟩ := embed_params q
  have hA_eq : A = 2 ^ h := rfl
  have hlin_h' : 10 * h + 20 < A := hlin_h
  have hhl : h + 1 ≤ A := by omega
  let v0 : Int := (A : Int) - 1 - y0
  obtain ⟨n, hn, hge, hpre⟩ := return_diag h q0 v0 (by rw [← hA_eq]; exact hq0) hv0_ge (by rw [← hA_eq]; omega) hmg
  have haux : ∀ j, j ≤ n →
      iter j (phys B A q0 y0) = phys B A (q0 + j) ((A : Int) - 1 - diagRun q0 j v0) ∧
      diagRun q0 j v0 ≤ v0 + ((h + 1) * j : Nat) := by
    intro j; induction j with
    | zero =>
      intro _
      refine ⟨by change phys B A q0 y0 = phys B A (q0 + 0) ((A : Int) - 1 - ((A : Int) - 1 - y0)); rw [Nat.add_zero]; congr 1; omega,
        by change v0 ≤ v0 + _; omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨horb, hle⟩ := ih (by omega)
      have hin := hpre j (by omega)
      have hrm := row_plus_step P h (q0 + j) ((A : Int) - 1 - diagRun q0 j v0) hP
        (by rw [← hA_eq]; omega) (by have := hin.2; omega) (by rw [← hA_eq]; have := hin.1; omega) (by rw [← hA_eq]; exact hhl)
      have hd : diagRun q0 (j + 1) v0 = diagStep (q0 + j) (diagRun q0 j v0) := by
        rw [diagRun_add]; rfl
      have hx : phys B A (q0 + j) ((A : Int) - 1 - diagRun q0 j v0) =
          B + (q0 + j) * A + ((A : Int) - 1 - diagRun q0 j v0).toNat := by unfold phys; omega
      have hst : step (phys B A (q0 + j) ((A : Int) - 1 - diagRun q0 j v0)) =
          phys B A (q0 + (j + 1)) ((A : Int) - 1 - diagRun q0 (j + 1) v0) := by
        rw [hx]; have h1 := hrm.1; have h2 := hrm.2.1
        change ((step (B + (q0 + j) * A + ((A : Int) - 1 - diagRun q0 j v0).toNat) : Nat) : Int) =
          (B : Int) + ((q0 + j + 1) * A : Nat) + _ at h1
        change (A : Int) - 1 - _ = diagStep (q0 + j) ((A : Int) - 1 - ((A : Int) - 1 - diagRun q0 j v0)) at h2
        rw [show (A : Int) - 1 - ((A : Int) - 1 - diagRun q0 j v0) = diagRun q0 j v0 by omega] at h2
        rw [show q0 + (j + 1) = q0 + j + 1 by omega, hd]; unfold phys; omega
      have hsv := s2_le_of_lt_pow h (diagRun q0 j v0).toNat (by rw [← hA_eq]; omega)
      have hm : (h + 1) * (j + 1) = (h + 1) * j + (h + 1) := Nat.mul_succ _ _
      exact ⟨by rw [iter_step_last, horb, hst], by rw [hd]; unfold diagStep; omega⟩
  have hpos_n : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h1
    · rw [h0] at hge; change (A : Int) ≤ v0 at hge; omega
    · exact h1
  obtain ⟨horb, hle_n⟩ := haux n (Nat.le_refl _)
  obtain ⟨_, hle_p⟩ := haux (n - 1) (by omega)
  have hin_p := hpre (n - 1) (by omega)
  have hrm := row_plus_step P h (q0 + (n - 1)) ((A : Int) - 1 - diagRun q0 (n - 1) v0) hP
    (by rw [← hA_eq]; omega) (by have := hin_p.2; omega) (by rw [← hA_eq]; have := hin_p.1; omega) (by rw [← hA_eq]; exact hhl)
  have hd : diagRun q0 n v0 = diagStep (q0 + (n - 1)) (diagRun q0 (n - 1) v0) := by
    conv => lhs; rw [show n = (n - 1) + 1 by omega]
    rw [diagRun_add]; rfl
  have hvn_hi : diagRun q0 n v0 - A ≤ (h : Int) := by
    have h2 := hrm.2.1; have h3 := hrm.2.2
    change (A : Int) - 1 - _ = diagStep (q0 + (n - 1)) ((A : Int) - 1 - ((A : Int) - 1 - diagRun q0 (n - 1) v0)) at h2
    rw [show (A : Int) - 1 - ((A : Int) - 1 - diagRun q0 (n - 1) v0) = diagRun q0 (n - 1) v0 by omega] at h2
    rw [hd, ← h2]; omega
  have heq_y : (A : Int) - 1 - diagRun q0 n v0 = -1 - (diagRun q0 n v0 - A) := by omega
  exact ⟨q0 + n, diagRun q0 n v0 - A, by omega, hn, by omega, hvn_hi,
    by rw [show q0 + n - q0 = n by omega]; omega,
    by rw [← heq_y, ← horb]; exact onRiver_iter _ _⟩

/-- Finish a row-`A` state of interval 1 into one of the three entry cases for interval 2:
    row 0 small (`0 ≤ y ≤ h + 9k/5`), row 1 small (`0 ≤ y ≤ h`), or row 0 large (`A/8 - 1 ≤ y < A`). -/
private theorem end_I1_to_I2 (q P : Nat) (hP : s2 P = cc q) :
    let h := hh q
    let k := kk q
    let A := AA q
    let B := P * A ^ 2
    ∀ (yA : Int), -((h + 1 : Nat) : Int) ≤ yA → yA ≤ (h : Int) + ((9 * k / 5 : Nat) : Int) →
      (∃ y, OnRiver (phys B A A yA) (B + A ^ 2 + y.toNat) ∧ 0 ≤ y ∧ y ≤ (h : Int) + ((9 * k / 5 : Nat) : Int)) ∨
      (∃ y, OnRiver (phys B A A yA) (B + A ^ 2 + A + y.toNat) ∧ 0 ≤ y ∧ y ≤ (h : Int)) ∨
      (∃ y, OnRiver (phys B A A yA) (B + A ^ 2 + y.toNat) ∧ (A : Int) - 1 - 7 * (A : Int) / 8 ≤ y ∧ y < (A : Int)) := by
  intro h k A B yA hlo hhi
  have hp := embed_params q
  have hlin_h : 10 * h + 20 < A := hp.2.2.1
  have hhl : h + 1 ≤ A := by omega
  by_cases h0 : 0 ≤ yA
  · exact Or.inl ⟨yA, by unfold phys; rw [show (B : Int) + (A * A : Nat) + yA = ((B + A ^ 2 + yA.toNat : Nat) : Int) by rw [Nat.pow_two]; omega]; exact ⟨0, rfl⟩, h0, hhi⟩
  · have hA_pos : 1 ≤ A := by omega
    have hrm := row_minus_step P h A yA hP hA_pos (Nat.le_refl _) (by rw [← show A = 2 ^ h from rfl]; omega) (by omega) hhl
    have hx : B + (A - 1) * A + (A - 1 - (-1 - yA).toNat) = phys B A A yA := by
      have h1 := hrm.1
      change (B + (A - 1) * A + (A - 1 - (-1 - yA).toNat) : Nat) = (B : Int) + (A * A : Nat) + yA at h1
      unfold phys; omega
    let y' := yA + (s2 (A - 1) : Int) - 1 - (s2 (-1 - yA).toNat : Int)
    have hst : ((step (phys B A A yA) : Nat) : Int) = (B : Int) + ((A + 1) * A : Nat) + y' := by
      rw [← hx]; exact hrm.2.1
    have hy'_hi : y' ≤ (h : Int) := hrm.2.2.2
    have hsv := s2_le_of_lt_pow h (-1 - yA).toNat (by change _ < A; omega)
    have hsA1 : s2 (A - 1) = h := s2_pow_pred h
    have hy'_lo : -((2 * h + 2 : Nat) : Int) ≤ y' := by rw [hsA1] at *; omega
    by_cases hpos' : 0 ≤ y'
    · exact Or.inr (Or.inl ⟨y', by
        have hstep_eq : step (phys B A A yA) = B + A ^ 2 + A + y'.toNat := by
          rw [Nat.succ_mul, Nat.pow_two] at *; omega
        exact ⟨1, by simp [iter, hstep_eq]⟩, hpos', hy'_hi⟩)
    · -- Wait: `y' = yA + h - 1 - s2(-1-yA) ∈ [-h - 2, -1]` (in fact `y' ≥ -1 - 2*h - 1`, so `A + y' ∈ [A/8 - 1, A)`!).
      exact Or.inr (Or.inr ⟨(A : Int) + y', by
        have hstep_eq : step (phys B A A yA) = B + A ^ 2 + ((A : Int) + y').toNat := by
          rw [Nat.succ_mul, Nat.pow_two] at *; omega
        exact ⟨1, by simp [iter, hstep_eq]⟩, by omega, by omega⟩)

private theorem single_interval_exit (q P : Nat) (hP : s2 P = cc q) :
    let h := hh q
    let k := kk q
    let A := AA q
    let B := P * A ^ 2
    ∀ q0 (y0 : Int),
      (q0 = 0 ∧ 0 ≤ y0 ∧ y0 < (A : Int)) ∨
      (q0 = 1 ∧ 0 ≤ y0 ∧ y0 ≤ (A : Int) - 2 * h - 2) →
      (∃ yA, (OnRiver (B + q0 * A + y0.toNat) (B + A ^ 2 + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int) + (9 * k / 5 : Nat)) ∨
             (OnRiver (B + q0 * A + y0.toNat) (B + A ^ 2 + A + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int))) ∨
      (∃ yA, OnRiver (B + q0 * A + y0.toNat) (B + A ^ 2 + yA.toNat) ∧
        (A : Int) - 1 - 7 * (A : Int) / 8 ≤ yA ∧ yA < (A : Int)) := by
  intro h k A B q0 y0 hstart
  have hp := embed_params q
  have hA2 : A = 2 * (A / 2) := by
    have hh_pos : 1 ≤ h := by have := hp.2.2.2.2.2.2.2.2.2.2.1; omega
    have hpred := pow2_pred hh_pos
    change 2 ^ h = 2 * (2 ^ h / 2)
    omega
  have hphys0 : phys B A q0 y0 = B + q0 * A + y0.toNat := by
    unfold phys; rcases hstart with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> omega
  have hwrap : ∀ yA, (OnRiver (phys B A q0 y0) (B + A ^ 2 + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int) + ((9 * k / 5 : Nat) : Int)) ∨
      (OnRiver (phys B A q0 y0) (B + A ^ 2 + A + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int)) ∨
      (OnRiver (phys B A q0 y0) (B + A ^ 2 + yA.toNat) ∧ (A : Int) - 1 - 7 * (A : Int) / 8 ≤ yA ∧ yA < (A : Int)) →
      (∃ yA, (OnRiver (B + q0 * A + y0.toNat) (B + A ^ 2 + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int) + (9 * k / 5 : Nat)) ∨
             (OnRiver (B + q0 * A + y0.toNat) (B + A ^ 2 + A + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int))) ∨
      (∃ yA, OnRiver (B + q0 * A + y0.toNat) (B + A ^ 2 + yA.toNat) ∧
        (A : Int) - 1 - 7 * (A : Int) / 8 ≤ yA ∧ yA < (A : Int)) := by
    intro yA hcase; rw [hphys0] at hcase
    rcases hcase with a | b | c
    · exact Or.inl ⟨yA, Or.inl a⟩
    · exact Or.inl ⟨yA, Or.inr b⟩
    · exact Or.inr ⟨yA, c⟩
  have hfinish_late : ∀ q1 (y1 : Int), q1 ≤ A → 2 ^ (6 * k + 3) ≤ q1 - 1 →
      -((h + 1 : Nat) : Int) ≤ y1 → y1 ≤ (h : Int) →
      OnRiver (phys B A q0 y0) (phys B A q1 y1) →
      (∃ yA, (OnRiver (B + q0 * A + y0.toNat) (B + A ^ 2 + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int) + (9 * k / 5 : Nat)) ∨
             (OnRiver (B + q0 * A + y0.toNat) (B + A ^ 2 + A + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int))) ∨
      (∃ yA, OnRiver (B + q0 * A + y0.toNat) (B + A ^ 2 + yA.toNat) ∧
        (A : Int) - 1 - 7 * (A : Int) / 8 ≤ yA ∧ yA < (A : Int)) := by
    intro q1 y1 hqA hJ hlo hhi hre
    obtain ⟨yA, hre2, hloA, hhiA⟩ := late_to_end q P hP q1 y1 hqA hJ hlo hhi
    rcases end_I1_to_I2 q P hP yA hloA hhiA with ⟨y, hr, a, b⟩ | ⟨y, hr, a, b⟩ | ⟨y, hr, a, b⟩
    · exact hwrap y (Or.inl ⟨onRiver_trans (onRiver_trans hre hre2) hr, a, b⟩)
    · exact hwrap y (Or.inr (Or.inl ⟨onRiver_trans (onRiver_trans hre hre2) hr, a, b⟩))
    · exact hwrap y (Or.inr (Or.inr ⟨onRiver_trans (onRiver_trans hre hre2) hr, a, b⟩))
  -- From any negative state `(q1, -1 - v1)` with `1 ≤ q1 ≤ A` and `0 ≤ v1 ≤ h`, finish interval 1!
  have hloop : ∀ d q1 (v1 : Int), A - q1 ≤ d → 1 ≤ q1 → q1 ≤ A → 0 ≤ v1 → v1 ≤ (h : Int) →
      OnRiver (phys B A q0 y0) (phys B A q1 (-1 - v1)) →
      (∃ yA, (OnRiver (B + q0 * A + y0.toNat) (B + A ^ 2 + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int) + (9 * k / 5 : Nat)) ∨
             (OnRiver (B + q0 * A + y0.toNat) (B + A ^ 2 + A + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int))) ∨
      (∃ yA, OnRiver (B + q0 * A + y0.toNat) (B + A ^ 2 + yA.toNat) ∧
        (A : Int) - 1 - 7 * (A : Int) / 8 ≤ yA ∧ yA < (A : Int)) := by
    intro d; induction d with
    | zero =>
      intro q1 v1 hd hq1 hqA hv0 hvh hre
      have : q1 = A := by omega
      subst this
      rcases end_I1_to_I2 q P hP (-1 - v1) (by omega) (by omega) with ⟨y, hr, a, b⟩ | ⟨y, hr, a, b⟩ | ⟨y, hr, a, b⟩
      · exact hwrap y (Or.inl ⟨onRiver_trans hre hr, a, b⟩)
      · exact hwrap y (Or.inr (Or.inl ⟨onRiver_trans hre hr, a, b⟩))
      · exact hwrap y (Or.inr (Or.inr ⟨onRiver_trans hre hr, a, b⟩))
    | succ d ih =>
      intro q1 v1 hd hq1 hqA hv0 hvh hre
      by_cases hJ : 2 ^ (6 * k + 3) ≤ q1 - 1
      · exact hfinish_late q1 (-1 - v1) hqA hJ (by omega) (by omega) hre
      · rcases neg_run_exit q P hP q1 v1 hq1 hqA hv0 (by omega) with
          ⟨q2, y2, hlt, hle, h0, h1, hre2⟩ | ⟨q2, vn, hle1, hle2, h0, h1, hJ_ok, hre2⟩ |
          ⟨v_out, hv0', hvA', hall, hv_eq, hre2⟩
        · by_cases hq2A : q2 = A + 1
          · subst hq2A
            have heq : phys B A (A + 1) y2 = B + A ^ 2 + A + y2.toNat := by
              unfold phys; rw [Nat.succ_mul, Nat.pow_two]; omega
            exact hwrap y2 (Or.inr (Or.inl ⟨by rw [← heq]; exact onRiver_trans hre hre2, h0, h1⟩))
          · by_cases hq2eqA : q2 = A
            · subst hq2eqA
              rcases end_I1_to_I2 q P hP y2 (by omega) (by omega) with ⟨y, hr, a, b⟩ | ⟨y, hr, a, b⟩ | ⟨y, hr, a, b⟩
              · exact hwrap y (Or.inl ⟨onRiver_trans (onRiver_trans hre hre2) hr, a, b⟩)
              · exact hwrap y (Or.inr (Or.inl ⟨onRiver_trans (onRiver_trans hre hre2) hr, a, b⟩))
              · exact hwrap y (Or.inr (Or.inr ⟨onRiver_trans (onRiver_trans hre hre2) hr, a, b⟩))
            · rcases pos_to_neg q P hP q2 y2 (by omega) h0 h1 with
                ⟨yA, hre3, a, b⟩ | ⟨q3, v3, hlt3, hle3, a, b, hre3⟩
              · have heq : phys B A A yA = B + A ^ 2 + yA.toNat := by
                  unfold phys; rw [Nat.pow_two]; omega
                exact hwrap yA (Or.inl ⟨by rw [← heq]; exact onRiver_trans (onRiver_trans hre hre2) hre3, a, b⟩)
              · exact ih q3 v3 (by omega) (by omega) hle3 a b (onRiver_trans (onRiver_trans hre hre2) hre3)
        · exact hfinish_late q2 (-1 - vn) hle2 (hJ_ok hvh) (by omega) (by omega) (onRiver_trans hre hre2)
        · have hJ_half : 2 ^ (6 * k + 3) < A / 2 := by
            have hJb : (h + 1) * (2 ^ (6 * k + 3) + 2) < A - h := hp.2.2.2.2.2.2.1
            have h1 := Nat.mul_le_mul_right (2 ^ (6 * k + 3) + 2) (show 2 ≤ h + 1 by have := hp.2.2.2.2.2.2.2.2.2.2.1; omega)
            omega
          have hcap := cap h (diagRun (q1 - 1) (A / 2 - (q1 - 1)) v1) (by have := hp.2.2.2.2.2.2.2.2.2.2.1; have := hp.2.1; omega)
            (fun j hj => by
              have h1 := hall (A / 2 + j) (by omega) (by change j ≤ A / 2 at hj; omega)
              rw [show A / 2 + j - (q1 - 1) = (A / 2 - (q1 - 1)) + j by omega,
                  diagRun_add, show q1 - 1 + (A / 2 - (q1 - 1)) = A / 2 by omega] at h1
              exact h1)
          change 8 * diagRun (A / 2) (A / 2) (diagRun (q1 - 1) (A / 2 - (q1 - 1)) v1) ≤ 7 * (A : Int) at hcap
          have hv_cap : 8 * v_out ≤ 7 * (A : Int) := by
            rw [hv_eq, show A - (q1 - 1) = (A / 2 - (q1 - 1)) + A / 2 by omega,
                diagRun_add, show q1 - 1 + (A / 2 - (q1 - 1)) = A / 2 by omega]
            exact hcap
          have heq : phys B A (A + 1) (-1 - v_out) = B + A ^ 2 + ((A : Int) - 1 - v_out).toNat := by
            unfold phys; rw [Nat.succ_mul, Nat.pow_two]; omega
          exact hwrap ((A : Int) - 1 - v_out) (Or.inr (Or.inr ⟨by rw [← heq]; exact onRiver_trans hre hre2, by omega, by omega⟩))
  obtain ⟨q1, v1, hlt1, hle1, hv0, hvh, _, hre1⟩ := pos_return_to_neg q P hP q0 y0
    (by rcases hstart with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega)
    (by rcases hstart with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> omega)
    (by rcases hstart with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> omega)
    (by rcases hstart with ⟨rfl, _, h1⟩ | ⟨rfl, _, h1⟩ <;> omega)
    (by rcases hstart with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
        · exact Or.inl (by decide)
        · exact Or.inl (by decide))
  exact hloop (A - q1) q1 v1 (Nat.le_refl _) (by omega) hle1 hv0 hvh hre1

private theorem interval2_band_of_I2 (q : Nat) (yA : Int)
    (hlo : -((hh q + 1 : Nat) : Int) ≤ yA)
    (hhi : yA ≤ (hh q : Int) + ((9 * kk q / 5 : Nat) : Int)) :
    InBand q (phys ((4 * aa q + 2) * AA q ^ 2) (AA q) (AA q) yA) := by
  have hB3_eq : (4 * aa q + 2) * AA q ^ 2 + AA q ^ 2 = third q := by
    change (4 * aa q + 2) * AA q ^ 2 + AA q ^ 2 = (4 * aa q + 1) * AA q ^ 2 + 2 * AA q ^ 2
    rw [show 4 * aa q + 2 = (4 * aa q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
  unfold InBand phys
  have hsum : (((4 * aa q + 2) * AA q ^ 2 : Nat) : Int) + (AA q * AA q : Nat) + yA =
      (third q : Int) + yA := by
    rw [← Nat.pow_two, show (((4 * aa q + 2) * AA q ^ 2 : Nat) : Int) + ((AA q ^ 2 : Nat) : Int) =
      (((4 * aa q + 2) * AA q ^ 2 + AA q ^ 2 : Nat) : Int) by omega, hB3_eq]
  rw [hsum]; omega

private theorem interval2_from_early_neg (q : Nat) (q1 : Nat) (v1 : Int)
    (hq1 : 1 ≤ q1) (hq3 : q1 ≤ 3) (hv0 : 0 ≤ v1) (hvh : v1 ≤ (hh q : Int)) :
    ∃ y, InBand q y ∧ OnRiver (phys ((4 * aa q + 2) * AA q ^ 2) (AA q) q1 (-1 - v1)) y := by
  have ⟨hk_ge, _, hlin_h, _, h2h3, _, hJ_bound, h2k_lt, hc_ge, _, hh_pos, _, hJ_lt⟩ := embed_params q
  have hps2 : s2 (4 * aa q + 2) = cc q := (prefix_s2 q).2.1
  let h := hh q
  let k := kk q
  let A := AA q
  let B2 := (4 * aa q + 2) * A ^ 2
  have hA_eq : A = 2 ^ h := rfl
  have hlin_h' : 10 * h + 20 < A := hlin_h
  have hJ_bound' : (h + 1) * (2 ^ (6 * k + 3) + 2) < A - h := hJ_bound
  have hJ_lt' : 2 ^ (6 * k + 3) < A := hJ_lt
  have hhl : h + 1 ≤ A := by omega
  have hfinish_relabel : ∀ a (va : Int), a < A → (a : Int) ≤ va → va ≤ (h : Int) + 56 →
      (a ≤ 56 ∨ (a : Int) + 16 ≤ va) →
      ∃ y, InBand q y ∧ OnRiver (phys B2 A (a + 1) (-1 - va)) y := by
    intro a va ha hva hvb hmg
    obtain ⟨n, hn, hge, hpre⟩ := return_diag h a va ha hva (by omega) hmg
    have haux : ∀ j, j ≤ n →
        iter j (phys B2 A (a + 1) (-1 - va)) = phys B2 A (a + 1 + j) (-1 - diagRun a j va) ∧
        diagRun a j va ≤ va + ((h + 1) * j : Nat) := by
      intro j; induction j with
      | zero => intro _; simp [iter, diagRun]
      | succ j ih =>
        intro hj
        obtain ⟨horb, hle⟩ := ih (by omega)
        have hin := hpre j (by omega)
        have hrm := row_minus_step (4 * aa q + 2) h (a + 1 + j) (-1 - diagRun a j va) hps2
          (by omega) (by change a + 1 + j ≤ A; omega)
          (by change -((A : Int)) ≤ _; omega) (by omega) hhl
        rw [show -1 - (-1 - diagRun a j va) = diagRun a j va by omega,
            show a + 1 + j - 1 = a + j by omega] at hrm
        have hd : diagRun a (j + 1) va = diagStep (a + j) (diagRun a j va) := by
          rw [diagRun_add]; rfl
        have hx : B2 + (a + j) * A + (A - 1 - (diagRun a j va).toNat) = phys B2 A (a + 1 + j) (-1 - diagRun a j va) := by
          have h1 := hrm.1
          change ((B2 + (a + j) * A + (A - 1 - (diagRun a j va).toNat) : Nat) : Int) =
            (B2 : Int) + ((a + 1 + j) * A : Nat) + (-1 - diagRun a j va) at h1
          unfold phys; omega
        have hst : step (phys B2 A (a + 1 + j) (-1 - diagRun a j va)) =
            phys B2 A (a + 1 + (j + 1)) (-1 - diagRun a (j + 1) va) := by
          rw [← hx]; have h2 := hrm.2.1; have h3 := hrm.2.2.1
          change ((step (B2 + (a + j) * A + (A - 1 - (diagRun a j va).toNat)) : Nat) : Int) =
            (B2 : Int) + ((a + 1 + j + 1) * A : Nat) + _ at h2
          rw [show a + 1 + (j + 1) = a + 1 + j + 1 by omega, hd]; unfold phys; omega
        have hsv := s2_le_of_lt_pow h (diagRun a j va).toNat (by change _ < A; omega)
        have hm : (h + 1) * (j + 1) = (h + 1) * j + (h + 1) := Nat.mul_succ _ _
        exact ⟨by rw [iter_step_last, horb, hst], by rw [hd]; unfold diagStep; omega⟩
    have hpos_n : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h1
      · rw [h0] at hge; simp only [diagRun] at hge; omega
      · exact h1
    obtain ⟨horb, hle_n⟩ := haux n (Nat.le_refl _)
    have hin_p := hpre (n - 1) (by omega)
    have hd : diagRun a n va = diagStep (a + (n - 1)) (diagRun a (n - 1) va) := by
      conv => lhs; rw [show n = (n - 1) + 1 by omega]
      rw [diagRun_add]; rfl
    have hvn_hi : diagRun a n va - A ≤ (h : Int) := by
      have hsv := s2_le_of_lt_pow h (diagRun a (n - 1) va).toNat (by change _ < A; omega)
      rw [hd]; unfold diagStep; omega
    have hrelabel : phys B2 A (a + 1 + n) (-1 - diagRun a n va) =
        phys B2 A (a + n) (-1 - (diagRun a n va - A)) := by
      unfold phys
      have : (a + n) * A + A = (a + 1 + n) * A := by
        rw [show a + 1 + n = (a + n) + 1 by omega, Nat.succ_mul]
      omega
    have hJ_ok : 2 ^ (6 * k + 3) ≤ a + n - 1 := by
      rcases Nat.lt_or_ge (a + n - 1) (2 ^ (6 * k + 3)) with hlt | hge'
      · have hJb2 : h + 56 + (h + 1) * (2 ^ (6 * k + 3) + 2) < A := by
          have ha : h + 1 ≤ 2 ^ (k + 1) := by
            have : 2 ^ (k + 1) = 2 * h := by change 2 ^ (k + 1) = 2 * 2 ^ k; rw [Nat.pow_succ]; omega
            omega
          have hb : 2 ^ (6 * k + 3) + 2 ≤ 2 ^ (6 * k + 4) := by
            have : 2 ^ (6 * k + 4) = 2 * 2 ^ (6 * k + 3) := by rw [Nat.pow_succ]; omega
            have := pow2_mono (show 1 ≤ 6 * k + 3 by omega); omega
          have hm := Nat.mul_le_mul ha hb
          rw [← Nat.pow_add, show k + 1 + (6 * k + 4) = 7 * k + 5 by omega] at hm
          have hlin7 := lin_le_pow_from 7 6 10 (by decide) (by decide) k (by omega)
          have h3 := pow2_mono (show 7 * k + 5 ≤ h - 1 by change _ ≤ 2 ^ k - 1; omega)
          have h4 := pow2_pred (show 1 ≤ h by omega)
          have hlin1 := lin_le_pow_from 1 2 10 (by decide) (by decide) (h - 1) (by
            have h1k := lin_le_pow_from 1 0 10 (by decide) (by decide) k (by omega)
            change 10 ≤ 2 ^ k - 1; omega)
          rw [hA_eq]; omega
        have hm := Nat.mul_le_mul_left (h + 1) (show n ≤ 2 ^ (6 * k + 3) + 2 by omega)
        have hsum_le : va + ((h + 1) * n : Nat) ≤ ((h + 56 + (h + 1) * (2 ^ (6 * k + 3) + 2) : Nat) : Int) := by omega
        omega
      · exact hge'
    obtain ⟨yA, hre2, hloA, hhiA⟩ := late_to_end q (4 * aa q + 2) hps2 (a + n)
      (-1 - (diagRun a n va - A)) (by omega) hJ_ok (by omega) (by omega)
    exact ⟨phys B2 A A yA, interval2_band_of_I2 q yA hloA hhiA,
      onRiver_trans (by rw [← hrelabel, ← horb]; exact onRiver_iter _ _) hre2⟩
  by_cases hge_i : ((q1 - 1 : Nat) : Int) ≤ v1
  · have := hfinish_relabel (q1 - 1) v1 (by omega) hge_i (by omega) (Or.inl (by omega))
    rwa [show q1 - 1 + 1 = q1 by omega] at this
  · obtain ⟨n, hn, hpre, hex⟩ := early_all (q1 - 1) v1.toNat (by omega) (by omega) (by omega)
    rw [show (v1.toNat : Int) = v1 by omega] at hpre hex
    have haux : ∀ j, j ≤ n →
        iter j (phys B2 A q1 (-1 - v1)) = phys B2 A (q1 + j) (-1 - diagRun (q1 - 1) j v1) := by
      intro j; induction j with
      | zero => intro _; simp [iter, diagRun]
      | succ j ih =>
        intro hj; have horb := ih (by omega); have hin := hpre j (by omega)
        have hrm := row_minus_step (4 * aa q + 2) h (q1 + j) (-1 - diagRun (q1 - 1) j v1) hps2
          (by omega) (by change q1 + j ≤ A; omega)
          (by change -((A : Int)) ≤ _; omega) (by omega) hhl
        rw [show -1 - (-1 - diagRun (q1 - 1) j v1) = diagRun (q1 - 1) j v1 by omega,
            show q1 + j - 1 = q1 - 1 + j by omega] at hrm
        have hd : diagRun (q1 - 1) (j + 1) v1 = diagStep (q1 - 1 + j) (diagRun (q1 - 1) j v1) := by
          rw [diagRun_add]; rfl
        have hx : B2 + (q1 - 1 + j) * A + (A - 1 - (diagRun (q1 - 1) j v1).toNat) =
            phys B2 A (q1 + j) (-1 - diagRun (q1 - 1) j v1) := by
          have h1 := hrm.1
          change ((B2 + (q1 - 1 + j) * A + (A - 1 - (diagRun (q1 - 1) j v1).toNat) : Nat) : Int) =
            (B2 : Int) + ((q1 + j) * A : Nat) + (-1 - diagRun (q1 - 1) j v1) at h1
          unfold phys; omega
        have hst : step (phys B2 A (q1 + j) (-1 - diagRun (q1 - 1) j v1)) =
            phys B2 A (q1 + (j + 1)) (-1 - diagRun (q1 - 1) (j + 1) v1) := by
          rw [← hx]; have h2 := hrm.2.1; have h3 := hrm.2.2.1
          change ((step (B2 + (q1 - 1 + j) * A + (A - 1 - (diagRun (q1 - 1) j v1).toNat)) : Nat) : Int) =
            (B2 : Int) + ((q1 + j + 1) * A : Nat) + _ at h2
          rw [show q1 + (j + 1) = q1 + j + 1 by omega, hd]; unfold phys; omega
        rw [iter_step_last, horb, hst]
    rcases hex with ⟨hneg1, hneg2⟩ | ⟨hge', hlt56⟩
    · let y_pos : Int := -1 - diagRun (q1 - 1) n v1
      have hrm := row_plus_step (4 * aa q + 2) h (q1 + n) y_pos hps2
        (by change q1 + n < A; omega) (by omega) (by change y_pos < (A : Int); omega) hhl
      have hsy := s2_le_of_lt_pow 3 y_pos.toNat (by
        have : (2 : Nat) ^ 3 = 8 := by decide
        omega)
      have hsq := s2_le_of_lt_pow 7 (q1 + n) (by
        have : (2 : Nat) ^ 7 = 128 := by decide
        omega)
      let y_next := y_pos + (s2 y_pos.toNat : Int) + (s2 (q1 + n) : Int) - (h : Int) - 1
      have hv_next : ((q1 + n + 16 : Nat) : Int) ≤ -1 - y_next ∧ -1 - y_next ≤ (h : Int) := by omega
      obtain ⟨y, hby, hre2⟩ := hfinish_relabel (q1 + n) (-1 - y_next) (by omega) (by omega) (by omega) (Or.inr hv_next.1)
      have hx : phys B2 A (q1 + n) y_pos = B2 + (q1 + n) * A + y_pos.toNat := by unfold phys; omega
      have hst : step (phys B2 A (q1 + n) y_pos) = phys B2 A (q1 + n + 1) (-1 - (-1 - y_next)) := by
        rw [hx]; have h1 := hrm.1
        change ((step (B2 + (q1 + n) * A + y_pos.toNat) : Nat) : Int) =
          (B2 : Int) + ((q1 + n + 1) * A : Nat) + y_next at h1
        unfold phys; omega
      have horb_n : OnRiver (phys B2 A q1 (-1 - v1)) (phys B2 A (q1 + n) y_pos) := by
        rw [← haux n (Nat.le_refl _)]; exact onRiver_iter _ _
      exact ⟨y, hby, onRiver_trans (onRiver_trans horb_n ⟨1, by simp [iter, hst]⟩) hre2⟩
    · have hvb : diagRun (q1 - 1) n v1 ≤ (h : Int) + 56 := by
        cases n with
        | zero => simp only [diagRun]; omega
        | succ n' =>
          have hp' := hpre n' (by omega)
          have hd : diagRun (q1 - 1) (n' + 1) v1 = diagStep (q1 - 1 + n') (diagRun (q1 - 1) n' v1) := by
            rw [diagRun_add]; rfl
          have hsv := s2_le_of_lt_pow h (diagRun (q1 - 1) n' v1).toNat (by change _ < A; omega)
          rw [hd]; unfold diagStep; omega
      obtain ⟨y, hby, hre2⟩ := hfinish_relabel (q1 - 1 + n) (diagRun (q1 - 1) n v1) (by omega)
        (by omega) hvb (Or.inl (by omega))
      rw [show q1 - 1 + n + 1 = q1 + n by omega] at hre2
      exact ⟨y, hby, onRiver_trans (by rw [← haux n (Nat.le_refl _)]; exact onRiver_iter _ _) hre2⟩

theorem two_intervals (q : Nat) :
    ∀ x, 1 ≤ x → x ≤ NN q → ∃ y, InBand q y ∧ OnRiver x y := by
  intro x hx1 hxN
  have ⟨hk_ge, _, hlin_h, _, _, _, _, h2k_lt, hc_ge, _, hh_pos, _, _⟩ := embed_params q
  have hps := prefix_s2 q
  let h := hh q
  let k := kk q
  let A := AA q
  let B1 := NN q
  let B2 := (4 * aa q + 2) * A ^ 2
  have hA_eq : A = 2 ^ h := rfl
  have hh_eq' : h = 2 ^ k := rfl
  have hlin_h' : 10 * h + 20 < A := hlin_h
  have h2k_lt' : 2 * k < h := h2k_lt
  have hhl : h + 1 ≤ A := by omega
  have hB2_eq : B2 = B1 + A ^ 2 := by
    change (4 * aa q + 2) * A ^ 2 = (4 * aa q + 1) * A ^ 2 + A ^ 2
    rw [show 4 * aa q + 2 = (4 * aa q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  obtain ⟨n0, hlo0, hhi0⟩ := enter_first_interval q x hx1 hxN
  have hre0 : OnRiver x (iter n0 x) := onRiver_iter x n0
  have hI1 : (∃ y, (OnRiver x (B2 + y.toNat) ∧ 0 ≤ y ∧ y ≤ (h : Int) + (9 * k / 5 : Nat)) ∨
                   (OnRiver x (B2 + A + y.toNat) ∧ 0 ≤ y ∧ y ≤ (h : Int))) ∨
             (∃ y, OnRiver x (B2 + y.toNat) ∧ (A : Int) - 1 - 7 * (A : Int) / 8 ≤ y ∧ y < (A : Int)) := by
    by_cases hltA : iter n0 x - B1 < A
    · have hst := single_interval_exit q (4 * aa q + 1) hps.1 0 ((iter n0 x - B1 : Nat) : Int)
        (Or.inl ⟨rfl, by omega, by omega⟩)
      have hx0 : B1 + 0 * A + ((iter n0 x - B1 : Nat) : Int).toNat = iter n0 x := by
        rw [Nat.zero_mul, Nat.add_zero]; exact Nat.add_sub_cancel' hlo0
      have hB2' : B1 + A ^ 2 = B2 := hB2_eq.symm
      change (∃ yA, (OnRiver (B1 + 0 * A + ((iter n0 x - B1 : Nat) : Int).toNat) (B1 + A ^ 2 + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int) + (9 * k / 5 : Nat)) ∨
        (OnRiver (B1 + 0 * A + ((iter n0 x - B1 : Nat) : Int).toNat) (B1 + A ^ 2 + A + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int))) ∨
        (∃ yA, OnRiver (B1 + 0 * A + ((iter n0 x - B1 : Nat) : Int).toNat) (B1 + A ^ 2 + yA.toNat) ∧
          (A : Int) - 1 - 7 * (A : Int) / 8 ≤ yA ∧ yA < (A : Int)) at hst
      rw [hx0, hB2'] at hst
      rcases hst with ⟨yA, hpair⟩ | ⟨yA, c⟩
      · exact Or.inl ⟨yA, hpair.elim (fun ⟨hr, a, b⟩ => Or.inl ⟨onRiver_trans hre0 hr, a, b⟩)
          (fun ⟨hr, a, b⟩ => Or.inr ⟨onRiver_trans hre0 hr, a, b⟩)⟩
      · exact Or.inr ⟨yA, onRiver_trans hre0 c.1, c.2.1, c.2.2⟩
    · have hcc_eq : cc q = A - h - 1 := rfl
      have hst := single_interval_exit q (4 * aa q + 1) hps.1 1 ((iter n0 x - B1 - A : Nat) : Int)
        (Or.inr ⟨rfl, by omega, by omega⟩)
      have hx0 : B1 + 1 * A + ((iter n0 x - B1 - A : Nat) : Int).toNat = iter n0 x := by omega
      have hB2' : B1 + A ^ 2 = B2 := hB2_eq.symm
      change (∃ yA, (OnRiver (B1 + 1 * A + ((iter n0 x - B1 - A : Nat) : Int).toNat) (B1 + A ^ 2 + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int) + (9 * k / 5 : Nat)) ∨
        (OnRiver (B1 + 1 * A + ((iter n0 x - B1 - A : Nat) : Int).toNat) (B1 + A ^ 2 + A + yA.toNat) ∧ 0 ≤ yA ∧ yA ≤ (h : Int))) ∨
        (∃ yA, OnRiver (B1 + 1 * A + ((iter n0 x - B1 - A : Nat) : Int).toNat) (B1 + A ^ 2 + yA.toNat) ∧
          (A : Int) - 1 - 7 * (A : Int) / 8 ≤ yA ∧ yA < (A : Int)) at hst
      rw [hx0, hB2'] at hst
      rcases hst with ⟨yA, hpair⟩ | ⟨yA, c⟩
      · exact Or.inl ⟨yA, hpair.elim (fun ⟨hr, a, b⟩ => Or.inl ⟨onRiver_trans hre0 hr, a, b⟩)
          (fun ⟨hr, a, b⟩ => Or.inr ⟨onRiver_trans hre0 hr, a, b⟩)⟩
      · exact Or.inr ⟨yA, onRiver_trans hre0 c.1, c.2.1, c.2.2⟩
  rcases hI1 with ⟨y0, hpair⟩ | ⟨y0, hre1, h0, h1⟩
  · rcases hpair with ⟨hre1, h0, h1⟩ | ⟨hre1, h0, h1⟩
    · have hrm0 := row_plus_step (4 * aa q + 2) h 0 y0 hps.2.1
        (by change 0 < A; omega) h0 (by change y0 < (A : Int); omega) hhl
      let y1 := y0 + (s2 y0.toNat : Int) + (s2 0 : Int) - (h : Int) - 1
      have hsy0 := s2_le_of_lt_pow (k + 1) y0.toNat (by
        have : 2 ^ (k + 1) = 2 * h := by rw [hh_eq', Nat.pow_succ]; omega
        omega)
      have hst0 : step (B2 + y0.toNat) = phys B2 A 1 y1 := by
        have h1' := hrm0.1
        change ((step (B2 + 0 * A + y0.toNat) : Nat) : Int) = (B2 : Int) + (1 * A : Nat) + y1 at h1'
        simp only [Nat.zero_mul, Nat.add_zero] at h1'
        unfold phys; omega
      by_cases h1n : y1 < 0
      · obtain ⟨y, hby, hre2⟩ := interval2_from_early_neg q 1 (-1 - y1) (Nat.le_refl _) (by decide) (by omega)
          (by have := hrm0.2.2; omega)
        rw [show -1 - (-1 - y1) = y1 by omega] at hre2
        exact ⟨y, hby, onRiver_trans (onRiver_trans hre1 ⟨1, hst0⟩) hre2⟩
      · have hrm1 := row_plus_step (4 * aa q + 2) h 1 y1 hps.2.1
          (by rw [← hA_eq]; omega) (by omega) (by have hz := s2_zero; rw [← hA_eq]; omega) (by rw [← hA_eq]; exact hhl)
        let y2 := y1 + (s2 y1.toNat : Int) + (s2 1 : Int) - (h : Int) - 1
        have hsy1 := s2_le_of_lt_pow (k + 1) y1.toNat (by
          have : 2 ^ (k + 1) = 2 * h := by rw [hh_eq', Nat.pow_succ]; omega
          have hz := s2_zero; omega)
        have hy2_neg : y2 < 0 := by have h1z := s2_one; have hz := s2_zero; omega
        have hst1 : step (phys B2 A 1 y1) = phys B2 A 2 y2 := by
          have hx : phys B2 A 1 y1 = B2 + 1 * A + y1.toNat := by unfold phys; omega
          rw [hx]; have h1' := hrm1.1
          change ((step (B2 + 1 * A + y1.toNat) : Nat) : Int) = (B2 : Int) + (2 * A : Nat) + y2 at h1'
          unfold phys; omega
        obtain ⟨y, hby, hre2⟩ := interval2_from_early_neg q 2 (-1 - y2) (by decide) (by decide) (by omega)
          (by have := hrm1.2.2; omega)
        rw [show -1 - (-1 - y2) = y2 by omega] at hre2
        exact ⟨y, hby, onRiver_trans (onRiver_trans hre1 ⟨2, by show step (step _) = _; rw [hst0, hst1]⟩) hre2⟩
    · have hrm0 := row_plus_step (4 * aa q + 2) h 1 y0 hps.2.1
        (by change 1 < A; omega) h0 (by change y0 < (A : Int); omega) hhl
      let y1 := y0 + (s2 y0.toNat : Int) + (s2 1 : Int) - (h : Int) - 1
      have hsy0 : s2 y0.toNat ≤ k := by
        rcases Nat.lt_or_ge y0.toNat h with hlt | hge
        · exact s2_le_of_lt_pow k y0.toNat hlt
        · rw [show y0.toNat = 2 ^ k by omega, s2_pow]; omega
      have hst0 : step (B2 + A + y0.toNat) = phys B2 A 2 y1 := by
        have h1' := hrm0.1
        change ((step (B2 + 1 * A + y0.toNat) : Nat) : Int) = (B2 : Int) + (2 * A : Nat) + y1 at h1'
        rw [Nat.one_mul] at h1'; unfold phys; omega
      by_cases h1n : y1 < 0
      · obtain ⟨y, hby, hre2⟩ := interval2_from_early_neg q 2 (-1 - y1) (by decide) (by decide) (by omega)
          (by have := hrm0.2.2; omega)
        rw [show -1 - (-1 - y1) = y1 by omega] at hre2
        exact ⟨y, hby, onRiver_trans (onRiver_trans hre1 ⟨1, hst0⟩) hre2⟩
      · have hrm1 := row_plus_step (4 * aa q + 2) h 2 y1 hps.2.1
          (by rw [← hA_eq]; omega) (by omega) (by have h1z := s2_one; rw [← hA_eq]; omega) (by rw [← hA_eq]; exact hhl)
        let y2 := y1 + (s2 y1.toNat : Int) + (s2 2 : Int) - (h : Int) - 1
        have hsy1 := s2_le_of_lt_pow k y1.toNat (by have h1z := s2_one; rw [← hh_eq']; omega)
        have hy2_neg : y2 < 0 := by have h2z := s2_two; have h1z := s2_one; omega
        have hst1 : step (phys B2 A 2 y1) = phys B2 A 3 y2 := by
          have hx : phys B2 A 2 y1 = B2 + 2 * A + y1.toNat := by unfold phys; omega
          rw [hx]; have h1' := hrm1.1
          change ((step (B2 + 2 * A + y1.toNat) : Nat) : Int) = (B2 : Int) + (3 * A : Nat) + y2 at h1'
          unfold phys; omega
        obtain ⟨y, hby, hre2⟩ := interval2_from_early_neg q 3 (-1 - y2) (by decide) (Nat.le_refl _) (by omega)
          (by have := hrm1.2.2; omega)
        rw [show -1 - (-1 - y2) = y2 by omega] at hre2
        exact ⟨y, hby, onRiver_trans (onRiver_trans hre1 ⟨2, by show step (step _) = _; rw [hst0, hst1]⟩) hre2⟩
  · obtain ⟨q1, v1, hlt1, hle1, hv0, hvh, hgrow, hre2⟩ :=
      pos_return_to_neg q (4 * aa q + 2) hps.2.1 0 y0 (by omega) (by omega) h1 (by omega) (Or.inl (by decide))
    have hJ_ok : 2 ^ (6 * k + 3) ≤ q1 - 1 := by
      rcases Nat.lt_or_ge (q1 - 1) (2 ^ (6 * k + 3)) with hlt | hge
      · have h1' := Nat.mul_le_mul_left (h + 1) (show q1 ≤ 2 ^ (6 * k + 3) + 2 by omega)
        have h8 : 8 * ((h + 1) * (2 ^ (6 * k + 3) + 2)) < A := by
          have ha : h + 1 ≤ 2 ^ (k + 1) := by
            have : 2 ^ (k + 1) = 2 * h := by rw [hh_eq', Nat.pow_succ]; omega
            omega
          have hb : 2 ^ (6 * k + 3) + 2 ≤ 2 ^ (6 * k + 4) := by
            have : 2 ^ (6 * k + 4) = 2 * 2 ^ (6 * k + 3) := by rw [Nat.pow_succ]; omega
            have := pow2_mono (show 1 ≤ 6 * k + 3 by omega); omega
          have hm := Nat.mul_le_mul ha hb
          rw [← Nat.pow_add, show k + 1 + (6 * k + 4) = 7 * k + 5 by omega] at hm
          have hlin := lin_le_pow_from 7 9 10 (by decide) (by decide) k (by omega)
          have h2h := pow2_mono (show 7 * k + 8 + 1 ≤ h by rw [hh_eq']; omega)
          have h8p : 8 * 2 ^ (7 * k + 5) = 2 ^ (7 * k + 8) := by
            rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, show 3 + (7 * k + 5) = 7 * k + 8 by omega]
          have hs := Nat.pow_succ 2 (7 * k + 8)
          have hpos := Nat.two_pow_pos (7 * k + 8)
          rw [hA_eq]; omega
        have hA8 : 8 * (y0 + 1) ≥ (A : Int) - 8 := by omega
        have h1_int : 8 * (y0 + 1) ≤ (8 * ((h + 1) * (2 ^ (6 * k + 3) + 2)) : Nat) := by
          rw [Nat.sub_zero] at hgrow
          have : y0 + 1 ≤ (((h + 1) * (2 ^ (6 * k + 3) + 2) : Nat) : Int) :=
            Int.le_trans hgrow (Int.ofNat_le.mpr h1')
          omega
        omega
      · exact hge
    have hphys0 : phys B2 A 0 y0 = B2 + y0.toNat := by unfold phys; omega
    rw [hphys0] at hre2
    obtain ⟨yA, hre3, hloA, hhiA⟩ := late_to_end q (4 * aa q + 2) hps.2.1 q1 (-1 - v1) hle1 hJ_ok (by omega) (by omega)
    exact ⟨phys B2 A A yA, interval2_band_of_I2 q yA hloA hhiA, onRiver_trans (onRiver_trans hre1 hre2) hre3⟩

theorem third_interval (q : Nat) (hP : Pe 1 (hh q)) :
    ∃ p, ∀ y, InBand q y → OnRiver y p := by
  have ⟨hk_ge, _, hlin_h, h6k_lt, h2h3, h2h3_10, _, h2k_lt, hc_ge, _, hh_pos, _, _⟩ := embed_params q
  have hps := prefix_s2 q
  let k := kk q
  let h := hh q
  let A := AA q
  let c := cc q
  let a := aa q
  let B := third q
  have hA_eq : A = 2 ^ h := rfl
  have hh_eq' : h = 2 ^ k := rfl
  have hc_eq : c = A - h - 1 := rfl
  have hlin_h' : 10 * h + 20 < A := hlin_h
  have h6k_lt' : 6 * k + 3 < h := h6k_lt
  have h2h3' : (2 * h) ^ 3 + 1 < A := h2h3
  have h2k_lt' : 2 * k < h := h2k_lt
  have hhl : h + 1 ≤ A := by omega
  have hA2_pow : 2 ^ (2 * h) = A * A := by
    rw [hA_eq, Nat.two_mul, Nat.pow_add]
  have hB_eq : B = (4 * a + 3) * A ^ 2 := by
    change (4 * a + 1) * A ^ 2 + 2 * A ^ 2 = (4 * a + 3) * A ^ 2
    simp only [Nat.add_mul, Nat.one_mul]; omega
  have hB2_eq : (4 * a + 2) * A ^ 2 + A ^ 2 = B := by
    rw [hB_eq]; simp only [Nat.add_mul, Nat.one_mul]; omega
  have hB_pow : B = (4 * a + 3) * 2 ^ (2 * h) := by
    rw [hB_eq, hA2_pow, Nat.pow_two]
  have hthird_step : ∀ j (z : Int), 1 ≤ j → j < A →
      -((A : Int)) < z → z < (A : Int) →
      let x := (B : Int) + (j * A : Nat) + z
      ((step x.toNat : Nat) : Int) = (B : Int) + ((j + 1) * A : Nat) + signedStep h 1 (A - j) z := by
    intro j z hj1 hjA hz1 hz2 x
    have hj_pos : 0 ≤ (B : Int) + (j * A : Nat) + z := by
      have : A ≤ j * A := Nat.le_mul_of_pos_left A hj1; omega
    have hq1m : (j + 1) * A = j * A + A := Nat.succ_mul j A
    by_cases hz0 : 0 ≤ z
    · have hx_eq : x.toNat = B + (j * A + z.toNat) := by omega
      have hlt : j * A + z.toNat < 2 ^ (2 * h) := by
        rw [hA2_pow]
        have := Nat.mul_le_mul_right A (show j + 1 ≤ A by omega)
        rw [Nat.succ_mul] at this; omega
      have hsp1 : s2 x.toNat = s2 (4 * a + 3) + s2 (j * A + z.toNat) := by
        rw [hx_eq, hB_pow]; exact s2_prefix (4 * a + 3) (2 * h) _ hlt
      have hsp2 : s2 (j * A + z.toNat) = s2 j + s2 z.toNat := s2_prefix j h z.toNat (by change _ < A; omega)
      have hsc : s2 (A - j - 1) + s2 j = h := by
        have := s2_compl h j (by change j < A; omega)
        rw [show 2 ^ h - 1 - j = A - j - 1 by rw [← hA_eq]; omega] at this; exact this
      unfold step signedStep
      rw [hsp1, hsp2, hps.2.2, if_pos hz0]; omega
    · have hw_lt : (-1 - z).toNat < A := by omega
      have hjm : (j - 1) * A + A = j * A := by
        have hsm := Nat.succ_mul (j - 1) A
        rw [show (j - 1).succ = j by omega] at hsm; exact hsm.symm
      have hx_eq : x.toNat = B + ((j - 1) * A + (A - 1 - (-1 - z).toNat)) := by omega
      have hlt : (j - 1) * A + (A - 1 - (-1 - z).toNat) < 2 ^ (2 * h) := by
        rw [hA2_pow]
        have := Nat.mul_le_mul_right A (show j ≤ A by omega)
        omega
      have hsp1 : s2 x.toNat = s2 (4 * a + 3) + s2 ((j - 1) * A + (A - 1 - (-1 - z).toNat)) := by
        rw [hx_eq, hB_pow]; exact s2_prefix (4 * a + 3) (2 * h) _ hlt
      have hsp2 : s2 ((j - 1) * A + (A - 1 - (-1 - z).toNat)) = s2 (j - 1) + s2 (A - 1 - (-1 - z).toNat) :=
        s2_prefix (j - 1) h _ (by change _ < A; omega)
      have hsc_w : s2 (A - 1 - (-1 - z).toNat) + s2 (-1 - z).toNat = h := s2_compl h _ hw_lt
      have hsc_t : s2 (A - j) + s2 (j - 1) = h := by
        have := s2_compl h (j - 1) (by change j - 1 < A; omega)
        rw [show 2 ^ h - 1 - (j - 1) = A - j by rw [← hA_eq]; omega] at this; exact this
      unfold step signedStep
      rw [hsp1, hsp2, hps.2.2, if_neg hz0, show A - j - 1 + 1 = A - j by omega]
      omega
  let z_star : Int := signedRun h 1 (2 ^ (h / 2)) 0
  let p_star : Nat := ((B : Int) + (A * A : Nat) + z_star).toNat
  refine ⟨p_star, fun y hy => ?_⟩
  let y0 : Int := (y : Int) - (B : Int)
  have hy0_lo : -((h + 1 : Nat) : Int) ≤ y0 := by unfold InBand at hy; omega
  have hy0_hi : y0 ≤ (h : Int) + ((9 * k / 5 : Nat) : Int) := by unfold InBand at hy; omega
  let y1 : Int := (step y : Int) - (B : Int) - (A : Int)
  have hy1_b : -((2 * h : Nat) : Int) ≤ y1 ∧ y1 ≤ (h : Int) := by
    by_cases h0 : 0 ≤ y0
    · have hy_eq : y = B + y0.toNat := by omega
      have hlt : y0.toNat < 2 ^ (2 * h) := by
        rw [hA2_pow]
        have hposA : 1 ≤ A := by omega
        have := Nat.le_mul_of_pos_left A hposA; omega
      have hsp : s2 y = s2 (4 * a + 3) + s2 y0.toNat := by
        rw [hy_eq, hB_pow]; exact s2_prefix (4 * a + 3) (2 * h) _ hlt
      have hsy : s2 y0.toNat ≤ k + 1 := by
        have : 2 ^ (k + 1) = 2 * h := by rw [hh_eq', Nat.pow_succ]; omega
        exact s2_le_of_lt_pow (k + 1) _ (by omega)
      change -((2 * h : Nat) : Int) ≤ (step y : Int) - B - A ∧ (step y : Int) - B - A ≤ h
      unfold step; rw [hsp, hps.2.2]; omega
    · have hw_lt : (-1 - y0).toNat < A := by omega
      have hrm := row_minus_step (4 * a + 2) h A y0 hps.2.1 (by change 1 ≤ A; omega) (Nat.le_refl _)
        (by change -((A : Int)) ≤ y0; omega) (by omega) hhl
      have hy_eq : ((4 * a + 2) * A ^ 2 + (A - 1) * A + (A - 1 - (-1 - y0).toNat) : Nat) = y := by
        have hAm : (A - 1) * A + A = A ^ 2 := by
          rw [Nat.pow_two]; have hsm := Nat.succ_mul (A - 1) A
          rw [show (A - 1).succ = A by omega] at hsm; exact hsm.symm
        omega
      have hsw : s2 (-1 - y0).toNat ≤ k + 1 := by
        have : 2 ^ (k + 1) = 2 * h := by rw [hh_eq', Nat.pow_succ]; omega
        exact s2_le_of_lt_pow (k + 1) _ (by omega)
      have hstep_eq : ((step y : Nat) : Int) = (((4 * a + 2) * A ^ 2 : Nat) : Int) + ((A + 1) * A : Nat) +
          (y0 + (s2 (A - 1) : Int) - 1 - (s2 (-1 - y0).toNat : Int)) := by
        have h2 := hrm.2.1
        change ((step ((4 * a + 2) * A ^ 2 + (A - 1) * A + (A - 1 - (-1 - y0).toNat)) : Nat) : Int) =
          (((4 * a + 2) * A ^ 2 : Nat) : Int) + ((A + 1) * A : Nat) +
          (y0 + (s2 (A - 1) : Int) - 1 - (s2 (-1 - y0).toNat : Int)) at h2
        rw [hy_eq] at h2; exact h2
      have hB_add : (4 * a + 2) * A ^ 2 + (A + 1) * A = B + A := by
        rw [Nat.add_mul A 1 A, Nat.one_mul, ← Nat.pow_two, ← Nat.add_assoc, hB2_eq]
      have hsA1 : s2 (A - 1) = h := s2_pow_pred h
      change -((2 * h : Nat) : Int) ≤ (step y : Int) - B - A ∧ (step y : Int) - B - A ≤ h
      rw [hstep_eq, hsA1]; omega
  let j_end := A - 2 ^ (h / 2)
  have hU_lt : 2 ^ (h / 2) < A := by
    have h1 := pow2_mono (show h / 2 + 1 ≤ h by omega)
    rw [Nat.pow_succ] at h1
    have hpos := Nat.two_pow_pos (h / 2)
    change 2 ^ (h / 2) < 2 ^ h; omega
  have hspec1 : RevBound 1 k (9 * k / 5) := (special q).1
  let ys : Nat → Int := fun n => signedSeg h 1 (A - (1 + n)) n y1
  have hys_step : ∀ n, 1 + n < A →
      ys (n + 1) = signedStep h 1 (A - (1 + n)) (ys n) := by
    intro n hn
    change signedSeg h 1 (A - (1 + (n + 1))) (n + 1) y1 =
      signedStep h 1 (A - (1 + n)) (signedSeg h 1 (A - (1 + n)) n y1)
    rw [signedSeg_step_last, show A - (1 + (n + 1)) + 1 = A - (1 + n) by omega]
  have hbounds : ∀ n, 1 + n ≤ A →
      -1 - (((2 * h) ^ 3 : Nat) : Int) ≤ ys n ∧ ys n ≤ (h : Int) + ((9 * k / 5 : Nat) : Int) := by
    have hW_pow : (2 * h) ^ 3 = (2 ^ (k + 1)) ^ 3 := by
      rw [show 2 * h = 2 ^ (k + 1) by rw [hh_eq', Nat.pow_succ]; omega]
    let Z : Nat → Nat := fun n => max k (ys n - (h : Int)).toNat
    let W : Nat → Nat := fun n => max (2 * h) (-1 - ys n).toNat
    have hsim : ∀ n, 1 + n ≤ A →
        W n ≤ ascRun (2 ^ (k + 1)) n ∧
        Z n ≤ runW 1 k h (1 + n) k ∧
        W n ≤ (2 * h) ^ 3 ∧ Z n ≤ 9 * k / 5 := by
      intro n; induction n with
      | zero =>
        intro _
        have hW0 : W 0 ≤ 2 ^ (k + 1) := by
          simp only [W, ys, signedSeg, Nat.add_zero]
          have : 2 ^ (k + 1) = 2 * h := by rw [hh_eq', Nat.pow_succ]; omega
          omega
        have hZ0 : Z 0 ≤ k := by simp only [Z, ys, signedSeg, Nat.add_zero]; omega
        have hW0_a := Nat.le_trans hW0 (ascRun_ge (2 ^ (k + 1)) 0)
        have hZ0_r := Nat.le_trans hZ0 (runW_ge 1 k h 1 k (Nat.le_refl _))
        exact ⟨hW0_a, hZ0_r,
          Nat.le_trans hW0_a (by rw [hW_pow]; exact asc (k + 1) (by omega) 0),
          Nat.le_trans hZ0_r (hspec1 h 1 (by change 1 ≤ A; omega))⟩
      | succ n ih =>
        intro hn
        obtain ⟨hWn, hZn, hWb, hZb⟩ := ih (by omega)
        have hs := hys_step n (by omega)
        have hA_lt_pos : (ys n).toNat < A := by
          have hlo_n : -1 - (((2 * h) ^ 3 : Nat) : Int) ≤ ys n := by simp only [W] at hWb; omega
          have hhi_n : ys n ≤ (h : Int) + ((9 * k / 5 : Nat) : Int) := by simp only [Z] at hZb; omega
          omega
        have hW_next : W (n + 1) ≤ ascRun (2 ^ (k + 1)) (n + 1) := by
          change max (2 * h) (-1 - ys (n + 1)).toNat ≤ _; rw [hs]; unfold signedStep
          by_cases hzn : ys n < 0
          · rw [if_neg (by omega)]
            have hsc : s2 (A - (1 + n) - 1 + 1) = h - s2 n := by
              rw [show A - (1 + n) - 1 + 1 = 2 ^ h - 1 - n by rw [← hA_eq]; omega]
              have := s2_compl h n (by change n < A; omega); omega
            have hG : (-1 - ys n).toNat + s2 (-1 - ys n).toNat ≤ G (-1 - ys n).toNat := by
              have := @step_le_G (-1 - ys n).toNat (-1 - ys n).toNat (Nat.le_refl _)
              unfold step at this; exact this
            have hGm := G_mono (show (-1 - ys n).toNat ≤ ascRun (2 ^ (k + 1)) n by
              simp only [W] at hWn; omega)
            have hsn_le : s2 n ≤ h := s2_le_of_lt_pow h n (by rw [← hA_eq]; omega)
            rw [hsc]; change max (2 * h) _ ≤ max (2 ^ (k + 1)) (G (ascRun (2 ^ (k + 1)) n) - s2 n)
            have h2k_eq : 2 ^ (k + 1) = 2 * h := by rw [hh_eq', Nat.pow_succ]; omega
            apply Nat.max_le.mpr
            constructor
            · rw [h2k_eq]; exact Nat.le_max_left _ _
            · exact Nat.le_trans (by omega) (Nat.le_max_right _ _)
          · rw [if_pos (by omega)]
            have hst := s2_le_of_lt_pow h (A - (1 + n) - 1) (by change _ < A; omega)
            have h2k_le : 2 * h ≤ ascRun (2 ^ (k + 1)) (n + 1) := by
              have := ascRun_ge (2 ^ (k + 1)) (n + 1)
              have he : 2 ^ (k + 1) = 2 * h := by rw [hh_eq', Nat.pow_succ]; omega
              omega
            omega
        have hZ_next : Z (n + 1) ≤ runW 1 k h (1 + (n + 1)) k := by
          rw [show 1 + (n + 1) = (1 + n) + 1 by omega, runW_step_at,
              show 2 ^ h - 1 - (1 + n) = A - (1 + n) - 1 by rw [← hA_eq]; omega]
          apply Nat.le_trans _ (cmpStep_mono (Int.le_refl 1) (Nat.le_refl k) hZn)
          change max k (ys (n + 1) - (h : Int)).toNat ≤ _; simp only [cmpStep]; rw [hs]; unfold signedStep
          by_cases hz0 : 0 ≤ ys n
          · rw [if_pos hz0]
            by_cases hzh : ys n < (h : Int)
            · have := s2_le_of_lt_pow k (ys n).toNat (by rw [← hh_eq']; omega)
              have hk_le : k ≤ max k (Z n - s2 (A - (1 + n) - 1)) := by omega
              omega
            · let x := (ys n - (h : Int)).toNat
              have hx_lt : x < h := by
                have hhi_n : ys n ≤ (h : Int) + ((9 * k / 5 : Nat) : Int) := by simp only [Z] at hZb; omega
                omega
              have hs_eq : s2 (ys n).toNat = 1 + s2 x := by
                rw [show (ys n).toNat = 2 ^ k + x by rw [← hh_eq']; omega]
                exact s2_add_pow k x hx_lt
              have hG : x + s2 x ≤ G x := by
                have := step_le_G (Nat.le_refl x); unfold step at this; exact this
              have hGm := G_mono (show x ≤ Z n by simp only [Z]; omega)
              rw [hs_eq]; omega
          · rw [if_neg hz0]
            have hlo_n : -1 - (((2 * h) ^ 3 : Nat) : Int) ≤ ys n := by simp only [W] at hWb; omega
            have hsn := s2_le_of_lt_pow h (-1 - ys n).toNat (by change _ < A; omega)
            omega
        exact ⟨hW_next, hZ_next,
          Nat.le_trans hW_next (by rw [hW_pow]; exact asc (k + 1) (by omega) (n + 1)),
          Nat.le_trans hZ_next (hspec1 h (1 + (n + 1)) (by change _ ≤ A; omega))⟩
    intro n hn
    have hres := hsim n hn
    simp only [W, Z] at hres; omega
  have horb : ∀ n, 1 + n ≤ j_end →
      iter (1 + n) y = ((B : Int) + ((1 + n) * A : Nat) + ys n).toNat := by
    intro n; induction n with
    | zero =>
      intro _; simp only [ys, Nat.add_zero, signedSeg, iter_step_last, iter, Nat.one_mul]
      change step y = ((B : Int) + A + ((step y : Int) - B - A)).toNat; omega
    | succ n ih =>
      intro hn
      have hj_le : j_end ≤ A := Nat.sub_le A _
      have hprev := ih (by omega)
      have hbn := hbounds n (by omega)
      have hin_neg : -(A : Int) < ys n := by omega
      have hin_pos : ys n < (A : Int) := by omega
      have hs := hthird_step (1 + n) (ys n) (by omega) (by omega) hin_neg hin_pos
      rw [show 1 + (n + 1) = (1 + n) + 1 by omega, iter_step_last, hprev]
      have hstep_cast : ((step ((B : Int) + ((1 + n) * A : Nat) + ys n).toNat : Nat) : Int) =
          (B : Int) + ((1 + n + 1) * A : Nat) + ys (n + 1) := by
        rw [hs]; congr 1
        exact (hys_step n (by omega)).symm
      omega
  have hj_le_A : j_end ≤ A := Nat.sub_le A _
  have hU_pos : 1 ≤ 2 ^ (h / 2) := Nat.two_pow_pos (h / 2)
  have hj_pos : 1 ≤ j_end := by omega
  have hmid_eq := horb (j_end - 1) (by omega)
  rw [show 1 + (j_end - 1) = j_end by omega] at hmid_eq
  have hz_b := hbounds (j_end - 1) (by omega)
  have h2h3_10' : (2 * h) ^ 3 + 1 ≤ (8 * h) ^ 10 := h2h3_10
  have hPe : signedRun h 1 (2 ^ (h / 2)) (ys (j_end - 1)) = signedRun h 1 (2 ^ (h / 2)) 0 :=
    hP (ys (j_end - 1)) 0 (by change -(((8 * h) ^ 10 : Nat) : Int) ≤ _; omega)
      (by change _ ≤ ((20 * h : Nat) : Int); omega)
      (by change -(((8 * h) ^ 10 : Nat) : Int) ≤ 0; omega)
      (by change 0 ≤ ((20 * h : Nat) : Int); omega)
  have hfinal : iter (2 ^ (h / 2)) (iter j_end y) = p_star := by
    have hrun_eq : ∀ u, u ≤ 2 ^ (h / 2) →
        iter u ((B : Int) + ((A - u) * A : Nat) + ys (A - u - 1)).toNat =
          ((B : Int) + (A * A : Nat) + signedRun h 1 u (ys (A - u - 1))).toNat := by
      intro u; induction u with
      | zero =>
        intro _; simp only [iter, signedRun, Nat.sub_zero]
      | succ u ih =>
        intro hu
        have hbn := hbounds (A - (u + 1) - 1) (by omega)
        have hin_neg : -(A : Int) < ys (A - (u + 1) - 1) := by omega
        have hin_pos : ys (A - (u + 1) - 1) < (A : Int) := by omega
        have hj_ge1 : 1 ≤ A - (u + 1) := by omega
        have hs := hthird_step (A - (u + 1)) (ys (A - (u + 1) - 1)) hj_ge1 (by omega) hin_neg hin_pos
        rw [show A - (A - (u + 1)) = u + 1 by omega,
            show A - (u + 1) + 1 = A - u by omega] at hs
        have hys_next : ys (A - u - 1) = signedStep h 1 (u + 1) (ys (A - (u + 1) - 1)) := by
          have hst := hys_step (A - (u + 1) - 1) (by omega)
          rw [show 1 + (A - (u + 1) - 1) = A - (u + 1) by omega,
              show A - (A - (u + 1)) = u + 1 by omega,
              show A - (u + 1) - 1 + 1 = A - u - 1 by omega] at hst
          exact hst
        have hstep_nat : step ((B : Int) + ((A - (u + 1)) * A : Nat) + ys (A - (u + 1) - 1)).toNat =
            ((B : Int) + ((A - u) * A : Nat) + ys (A - u - 1)).toNat := by
          rw [hys_next]; omega
        rw [iter_step, hstep_nat, ih (by omega), hys_next]
        rfl
    rw [hmid_eq]
    have := hrun_eq (2 ^ (h / 2)) (Nat.le_refl _)
    rw [show A - 2 ^ (h / 2) = j_end by rfl] at this
    rw [this, hPe]
  exact ⟨j_end + 2 ^ (h / 2), by rw [iter_add]; exact hfinal⟩

end Cand
end DR
