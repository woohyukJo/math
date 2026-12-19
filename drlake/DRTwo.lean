/-
  A096303 proof candidate, Section 5.1: the first two intervals. Rows of an interval whose prefix
  has digit sum `c`, where both branches follow eq. `diag`; positive and negative excursions;
  the strengthened late start; the general phases of the two intervals.
-/
import DRCap
namespace DR
namespace Cand

/-! ## Rows of an interval with prefix digit sum `c`

  Physical points `P·A² + q·A + y`; positive coordinate `y = A − 1 − v`, negative `y = −1 − w`.
  In both branches the coordinate `v` (resp. `w`) follows eq. `diag` with clock `q` (resp. `q − 1`). -/

def rowPos (P A q : Nat) (v : Int) : Int := ((P * A * A + q * A : Nat) : Int) + (A : Int) - 1 - v
def rowNeg (P A q : Nat) (w : Int) : Int := ((P * A * A + q * A : Nat) : Int) - 1 - w

theorem rowPos_eq_neg (P A q : Nat) (v : Int) : rowPos P A q v = rowNeg P A q (v - A) := by
  unfold rowPos rowNeg; omega

theorem rowNeg_relabel (P A q : Nat) (w : Int) : rowNeg P A (q + 1) w = rowNeg P A q (w - A) := by
  unfold rowNeg
  have : (q + 1) * A = q * A + A := Nat.succ_mul q A
  omega

theorem pos_step (c h P q X : Nat) (v : Int) (hP : s2 P = c) (hcA : c + 1 + h = 2 ^ h)
    (hq : q < 2 ^ h) (hv0 : 0 ≤ v) (hv : v < ((2 ^ h : Nat) : Int))
    (hX : (X : Int) = rowPos P (2 ^ h) q v) :
    (step X : Int) = rowPos P (2 ^ h) (q + 1) (diagStep q v) := by
  unfold rowPos at hX ⊢
  unfold step diagStep
  have hpre : (P * 2 ^ h + q) * 2 ^ h = P * 2 ^ h * 2 ^ h + q * 2 ^ h := Nat.add_mul _ _ _
  have hsucc : (q + 1) * 2 ^ h = q * 2 ^ h + 2 ^ h := Nat.succ_mul _ _
  have e : X = (P * 2 ^ h + q) * 2 ^ h + (2 ^ h - 1 - v.toNat) := by omega
  rw [e, s2_prefix _ h _ (by omega), s2_prefix P h q hq, hP]
  have := s2_compl h v.toNat (by omega)
  omega

theorem neg_step (c h P q X : Nat) (w : Int) (hP : s2 P = c) (hcA : c + 1 + h = 2 ^ h)
    (hq1 : 1 ≤ q) (hq : q ≤ 2 ^ h) (hw0 : 0 ≤ w) (hw : w < ((2 ^ h : Nat) : Int))
    (hX : (X : Int) = rowNeg P (2 ^ h) q w) :
    (step X : Int) = rowNeg P (2 ^ h) (q + 1) (diagStep (q - 1) w) := by
  unfold rowNeg at hX ⊢
  unfold step diagStep
  have hpre : (P * 2 ^ h + (q - 1)) * 2 ^ h = P * 2 ^ h * 2 ^ h + (q - 1) * 2 ^ h := Nat.add_mul _ _ _
  have hq' : (q - 1 + 1) * 2 ^ h = (q - 1) * 2 ^ h + 2 ^ h := Nat.succ_mul _ _
  rw [show q - 1 + 1 = q by omega] at hq'
  have hsucc : (q + 1) * 2 ^ h = q * 2 ^ h + 2 ^ h := Nat.succ_mul _ _
  have e : X = (P * 2 ^ h + (q - 1)) * 2 ^ h + (2 ^ h - 1 - w.toNat) := by omega
  rw [e, s2_prefix _ h _ (by omega), s2_prefix P h (q - 1) (by omega), hP]
  have := s2_compl h w.toNat (by omega)
  omega

theorem diagRun_succ (a n : Nat) (v : Int) : diagRun a (n + 1) v = diagStep (a + n) (diagRun a n v) := by
  rw [diagRun_add]; rfl

theorem pos_run (c h P q X : Nat) (v : Int) (hP : s2 P = c) (hcA : c + 1 + h = 2 ^ h)
    (hX : (X : Int) = rowPos P (2 ^ h) q v) :
    ∀ n, q + n ≤ 2 ^ h →
      (∀ j, j < n → 0 ≤ diagRun q j v ∧ diagRun q j v < ((2 ^ h : Nat) : Int)) →
      (iter step n X : Int) = rowPos P (2 ^ h) (q + n) (diagRun q n v) := by
  intro n
  induction n with
  | zero => intro _ _; exact hX
  | succ n ih =>
    intro hn hr
    rw [iter_succ', diagRun_succ, ← Nat.add_assoc]
    exact pos_step c h P (q + n) _ _ hP hcA (by omega) (hr n (by omega)).1 (hr n (by omega)).2
      (ih (by omega) (fun j hj => hr j (by omega)))

theorem neg_run (c h P q X : Nat) (w : Int) (hP : s2 P = c) (hcA : c + 1 + h = 2 ^ h) (hq1 : 1 ≤ q)
    (hX : (X : Int) = rowNeg P (2 ^ h) q w) :
    ∀ n, q + n ≤ 2 ^ h + 1 →
      (∀ j, j < n → 0 ≤ diagRun (q - 1) j w ∧ diagRun (q - 1) j w < ((2 ^ h : Nat) : Int)) →
      (iter step n X : Int) = rowNeg P (2 ^ h) (q + n) (diagRun (q - 1) n w) := by
  intro n
  induction n with
  | zero => intro _ _; exact hX
  | succ n ih =>
    intro hn hr
    rw [iter_succ', diagRun_succ, ← Nat.add_assoc, show q - 1 + n = q + n - 1 by omega]
    exact neg_step c h P (q + n) _ _ hP hcA (by omega) (by omega) (hr n (by omega)).1 (hr n (by omega)).2
      (ih (by omega) (fun j hj => hr j (by omega)))

/-- First exit of a run from a range: either it stays for `n + 1` times, or there is a first
    time `m ≤ n` outside. -/
theorem first_exit (p : Nat → Prop) [DecidablePred p] : ∀ n,
    (∀ j, j ≤ n → p j) ∨ ∃ m, m ≤ n ∧ (∀ j, j < m → p j) ∧ ¬ p m := by
  intro n
  induction n with
  | zero =>
    by_cases h0 : p 0
    · left; intro j hj; rw [show j = 0 by omega]; exact h0
    · right; exact ⟨0, Nat.le_refl _, fun j hj => absurd hj (Nat.not_lt_zero _), h0⟩
  | succ n ih =>
    rcases ih with h | ⟨m, hm, h1, h2⟩
    · by_cases hn : p (n + 1)
      · left; intro j hj
        rcases Nat.lt_or_ge j (n + 1) with h' | h'
        · exact h j (by omega)
        · rw [show j = n + 1 by omega]; exact hn
      · right; exact ⟨n + 1, Nat.le_refl _, fun j hj => h j (by omega), hn⟩
    · right; exact ⟨m, by omega, h1, h2⟩

/-! ## Late starts, strengthened -/

/-- Lemma 3's process is at its floor one step before `2^b` already (`b ≥ 6p + 3`). -/
theorem asc_ret_early (p b : Nat) (hp : 2 ≤ p) (hb : 6 * p + 3 ≤ b) :
    ascRun (2 ^ p) (2 ^ b - 1) = 2 ^ p := by
  have hA := asc p hp
  have hL : (2 ^ p) ^ 3 = 2 ^ (3 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [hL] at hA
  have hLb : 2 ^ (3 * p) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
  have hL1 : 2 ^ (3 * p + 1) = 2 * 2 ^ (3 * p) := by rw [Nat.pow_succ]; omega
  have hH4 : 4 ≤ 2 ^ p := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hp; simpa using this
  have hL0 := Nat.two_pow_pos (3 * p)
  generalize hLd : 2 ^ (3 * p) = L at hA hLb hL1 hL0
  have claim : ∀ r, r ≤ L → ascRun (2 ^ p) (2 ^ b - L + r) ≤ max (2 ^ p) (L - r) := by
    intro r
    induction r with
    | zero => intro _; have := hA (2 ^ b - L + 0); omega
    | succ r ih =>
      intro hr
      have ihr := ih (by omega)
      rw [show 2 ^ b - L + (r + 1) = (2 ^ b - L + r) + 1 by omega]
      simp only [ascRun]
      have hZ := hA (2 ^ b - L + r)
      generalize ascRun (2 ^ p) (2 ^ b - L + r) = Z at ihr hZ
      have hG := G_le_add Z (3 * p + 1) (by omega)
      have hc := s2_compl b (L - 1 - r) (by omega)
      rw [show 2 ^ b - 1 - (L - 1 - r) = 2 ^ b - L + r by omega] at hc
      have hs := s2_le_of_lt_pow (3 * p) (L - 1 - r) (by omega)
      omega
  have hfin := claim (L - 1) (by omega)
  rw [show 2 ^ b - L + (L - 1) = 2 ^ b - 1 by omega, show L - (L - 1) = 1 by omega,
    Nat.max_eq_left (by omega)] at hfin
  exact Nat.le_antisymm hfin (ascRun_ge _ _)

/-- A diag run from `w₀ ≤ H`, while nonnegative, is dominated by the forward process at floor `H`. -/
theorem diag_dom_fwd (H i0 : Nat) (w0 : Int) (hw0 : w0 ≤ H) : ∀ n,
    (∀ j, j < n → 0 ≤ diagRun i0 j w0) → diagRun i0 n w0 ≤ (fwdRun 1 H i0 n H : Int) := by
  intro n
  induction n with
  | zero => intro _; exact hw0
  | succ n ih =>
    intro hr
    have ihn := ih (fun j hj => hr j (by omega))
    have h0 := hr n (by omega)
    rw [diagRun_succ, fwdRun_add 1 H n i0 1]
    show _ ≤ ((fstep 1 H (i0 + n) (fwdRun 1 H i0 n H) : Nat) : Int)
    generalize fwdRun 1 H i0 n H = Y at ihn
    generalize diagRun i0 n w0 = x at ihn h0
    have := step_le_G (show x.toNat ≤ Y by omega)
    unfold step at this
    unfold diagStep fstep
    omega

/-- Late start from any clock `i₀ ≥ 2^(6p+3)`: the forward process stays `≤ H³`. -/
theorem late_bound (p i0 : Nat) (hp : 2 ≤ p) (hi : 2 ^ (6 * p + 3) ≤ i0) :
    ∀ n, fwdRun 1 (2 ^ p) i0 n (2 ^ p) ≤ (2 ^ p) ^ 3 := by
  intro n
  have h0 : i0 ≠ 0 := by have := Nat.two_pow_pos (6 * p + 3); omega
  have h1 := Nat.log2_self_le h0
  have h2 := @Nat.lt_log2_self i0
  have hb : 6 * p + 3 ≤ Nat.log2 i0 := (Nat.le_log2 h0).2 hi
  have hp2 : 2 ^ (Nat.log2 i0 + 1) = 2 * 2 ^ Nat.log2 i0 := by rw [Nat.pow_succ]; omega
  have := late_start (2 ^ p) _ (6 * p + 3) (asc_fwd p hp) n (Nat.log2 i0) (i0 - 2 ^ Nat.log2 i0) hb
    (by omega)
  rwa [show 2 ^ Nat.log2 i0 + (i0 - 2 ^ Nat.log2 i0) = i0 by omega] at this

/-- Late start, end of a block: from `2^b + t₀` (`b ≥ 6p + 3`) to the clock `2^(b+d+1) − 1` the
    forward process is back at its floor. -/
theorem late_end (p : Nat) (hp : 2 ≤ p) : ∀ d b t0, 6 * p + 3 ≤ b → t0 < 2 ^ b →
    fwdRun 1 (2 ^ p) (2 ^ b + t0) (2 ^ (b + d + 1) - 1 - (2 ^ b + t0)) (2 ^ p) = 2 ^ p := by
  have inblock : ∀ t0 l, fwdRun 0 (2 ^ p) t0 l (2 ^ p) ≤ fwdRun 0 (2 ^ p) 0 (t0 + l) (2 ^ p) := by
    intro t0 l
    rw [fwdRun_add 0 (2 ^ p) t0 0 l (2 ^ p), Nat.zero_add]
    exact fwdRun_mono (2 ^ p) (Int.le_refl 0) l t0 (fwdRun_ge 0 (2 ^ p) t0 0 (2 ^ p) (Nat.le_refl _))
  intro d
  induction d with
  | zero =>
    intro b t0 hb ht0
    have hp2 : 2 ^ (b + 0 + 1) = 2 * 2 ^ b := by rw [Nat.add_zero, Nat.pow_succ]; omega
    rw [hp2, show 2 * 2 ^ b - 1 - (2 ^ b + t0) = 2 ^ b - 1 - t0 by omega,
      fwdRun_shift 1 (2 ^ p) b _ t0 _ (by omega), show (1 : Int) - 1 = 0 from rfl]
    apply Nat.le_antisymm
    · have := inblock t0 (2 ^ b - 1 - t0)
      rw [show t0 + (2 ^ b - 1 - t0) = 2 ^ b - 1 by omega, ← ascRun_eq,
        asc_ret_early p b hp hb] at this
      exact this
    · exact fwdRun_ge 0 _ _ _ _ (Nat.le_refl _)
  | succ d ih =>
    intro b t0 hb ht0
    have hp2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
    have hbig : 2 ^ (b + 1) ≤ 2 ^ (b + (d + 1) + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hbig' : 2 * 2 ^ (b + 1) ≤ 2 ^ (b + (d + 1) + 1) := by
      rw [show b + (d + 1) + 1 = (b + 1) + d + 1 by omega, Nat.pow_succ]
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show b + 1 ≤ b + 1 + d by omega)
      omega
    rw [show 2 ^ (b + (d + 1) + 1) - 1 - (2 ^ b + t0) =
      (2 ^ b - t0) + (2 ^ (b + 1 + d + 1) - 1 - (2 ^ (b + 1) + 0)) by
        rw [show b + 1 + d + 1 = b + (d + 1) + 1 by omega]; omega,
      fwdRun_add, fwdRun_shift 1 (2 ^ p) b (2 ^ b - t0) t0 _ (by omega), show (1 : Int) - 1 = 0 from rfl]
    have h1 : fwdRun 0 (2 ^ p) t0 (2 ^ b - t0) (2 ^ p) = 2 ^ p := by
      apply Nat.le_antisymm
      · have := inblock t0 (2 ^ b - t0)
        rw [show t0 + (2 ^ b - t0) = 2 ^ b by omega, ← ascRun_eq, asc_ret p b hp hb] at this
        exact this
      · exact fwdRun_ge 0 _ _ _ _ (Nat.le_refl _)
    rw [h1, show 2 ^ b + t0 + (2 ^ b - t0) = 2 ^ (b + 1) + 0 by omega]
    exact ih (b + 1) 0 (by omega) (Nat.two_pow_pos _)

/-- Late start from any clock `2^(6p+3) ≤ i₀ < 2^e`: at clock `2^e − 1` the process is at `H`. -/
theorem late_bound_end (p i0 e : Nat) (hp : 2 ≤ p) (hi : 2 ^ (6 * p + 3) ≤ i0) (he : i0 < 2 ^ e) :
    fwdRun 1 (2 ^ p) i0 (2 ^ e - 1 - i0) (2 ^ p) = 2 ^ p := by
  have h0 : i0 ≠ 0 := by have := Nat.two_pow_pos (6 * p + 3); omega
  have h1 := Nat.log2_self_le h0
  have h2 := @Nat.lt_log2_self i0
  have hb : 6 * p + 3 ≤ Nat.log2 i0 := (Nat.le_log2 h0).2 hi
  have hbe : Nat.log2 i0 < e := (Nat.log2_lt h0).2 he
  have hp2 : 2 ^ (Nat.log2 i0 + 1) = 2 * 2 ^ Nat.log2 i0 := by rw [Nat.pow_succ]; omega
  have := late_end p hp (e - 1 - Nat.log2 i0) (Nat.log2 i0) (i0 - 2 ^ Nat.log2 i0) hb (by omega)
  rwa [show 2 ^ Nat.log2 i0 + (i0 - 2 ^ Nat.log2 i0) = i0 by omega,
    show Nat.log2 i0 + (e - 1 - Nat.log2 i0) + 1 = e by omega] at this


/-! ## Excursions -/

/-- Each step of eq. `diag` below `2^h` raises the state by at most `h + 1`. -/
theorem diag_incr (h a : Nat) (w0 : Int) : ∀ j,
    (∀ i, i < j → 0 ≤ diagRun a i w0 ∧ diagRun a i w0 < ((2 ^ h : Nat) : Int)) →
    diagRun a j w0 ≤ w0 + ((j * (h + 1) : Nat) : Int) := by
  intro j
  induction j with
  | zero => intro _; simp only [Nat.zero_mul]; show w0 ≤ w0 + 0; omega
  | succ j ih =>
    intro hr
    have ihj := ih (fun i hi => hr i (by omega))
    have hj := hr j (by omega)
    rw [diagRun_succ, Nat.succ_mul]
    have := s2_le_of_lt_pow h (diagRun a j w0).toNat (by omega)
    unfold diagStep
    omega

/-- **Positive excursion.** From a positive entry `0 ≤ y ≤ h` at row `q`, either row `A` is reached
    with `0 ≤ y ≤ h + B`, or a negative entry `0 ≤ w ≤ h` at a later row `≤ A`. The excess over `h`
    is dominated by the reverse process of floor `k` (`R₁(k) ≤ B`). -/
theorem pos_exc (k c h P B q X : Nat) (y : Int) (hh : h = 2 ^ k) (hP : s2 P = c)
    (hcA : c + 1 + h = 2 ^ h) (hB : RevBound 1 k B) (hBh : B + k + 2 ≤ h) (hhA4 : 4 * h ≤ 2 ^ h)
    (hq : q ≤ 2 ^ h) (hy0 : 0 ≤ y) (hy : y ≤ h)
    (hX : (X : Int) = rowPos P (2 ^ h) q (((2 ^ h : Nat) : Int) - 1 - y)) :
    (∃ X', OnRiver X X' ∧ ∃ y' : Int, 0 ≤ y' ∧ y' ≤ (h + B : Nat) ∧
      (X' : Int) = rowPos P (2 ^ h) (2 ^ h) (((2 ^ h : Nat) : Int) - 1 - y')) ∨
    (∃ X' q', OnRiver X X' ∧ q < q' ∧ q' ≤ 2 ^ h ∧ ∃ w : Int, 0 ≤ w ∧ w ≤ h ∧
      (X' : Int) = rowNeg P (2 ^ h) q' w) := by
  have hhA : h < 2 ^ h := lt_two_pow' h
  have hkh : k < h := by rw [hh]; exact lt_two_pow' k
  generalize hv : ((2 ^ h : Nat) : Int) - 1 - y = v0 at hX
  -- domination of the excess over `h`
  have dom : ∀ j, q + j ≤ 2 ^ h →
      (∀ i, i < j → 0 ≤ diagRun q i v0 ∧ diagRun q i v0 < ((2 ^ h : Nat) : Int)) →
      ((h : Int) ≤ ((2 ^ h : Nat) : Int) - 1 - diagRun q j v0 →
        ((2 ^ h : Nat) : Int) - 1 - diagRun q j v0 - h ≤ (runW 1 k h (q + j) k : Int)) := by
    intro j
    induction j with
    | zero => intro _ _ _; show _ - 1 - v0 - _ ≤ _; have := Int.ofNat_nonneg (runW 1 k h (q + 0) k); omega
    | succ j ih =>
      intro hqj hr hge
      have ihj := ih (by omega) (fun i hi => hr i (by omega))
      have hj := hr j (by omega)
      have hZ := hB h (q + j) (by omega)
      have hrun : runW 1 k h (q + (j + 1)) k =
          revStep 1 k (2 ^ h - 1 - (q + j)) (runW 1 k h (q + j) k) := by
        rw [show q + (j + 1) = q + j + 1 by omega]; rfl
      have hc1 : s2 (2 ^ h - 1 - (q + j)) + s2 (q + j) = h := s2_compl h (q + j) (by omega)
      rw [hrun]
      rw [diagRun_succ] at hge ⊢
      generalize runW 1 k h (q + j) k = Z at ihj hZ
      generalize diagRun q j v0 = x at ihj hj hge
      have hcx := s2_compl h x.toNat (by omega)
      unfold diagStep at hge ⊢
      unfold revStep
      rcases (show (h : Int) ≤ ((2 ^ h : Nat) : Int) - 1 - x ∨ ((2 ^ h : Nat) : Int) - 1 - x < h by omega)
        with hb | hb
      · have hz := ihj hb
        have hs := s2_add_pow k (2 ^ h - 1 - x.toNat - h) (by omega)
        rw [← hh, show h + (2 ^ h - 1 - x.toNat - h) = 2 ^ h - 1 - x.toNat by omega] at hs
        have := step_le_G (show 2 ^ h - 1 - x.toNat - h ≤ Z by omega)
        unfold step at this
        omega
      · have := s2_le_of_lt_pow k (2 ^ h - 1 - x.toNat) (by omega)
        omega
  have hp0 : 0 ≤ diagRun q 0 v0 ∧ diagRun q 0 v0 < ((2 ^ h : Nat) : Int) := by
    show 0 ≤ v0 ∧ v0 < _; omega
  rcases first_exit (fun j => 0 ≤ diagRun q j v0 ∧ diagRun q j v0 < ((2 ^ h : Nat) : Int)) (2 ^ h - q)
    with hall | ⟨m, hm, hpre, hout⟩
  · left
    have hrun := pos_run c h P q X v0 hP hcA hX (2 ^ h - q) (by omega) (fun j hj => hall j (by omega))
    rw [show q + (2 ^ h - q) = 2 ^ h by omega] at hrun
    have hd := dom (2 ^ h - q) (by omega) (fun j hj => hall j (by omega))
    have hl := hall (2 ^ h - q) (Nat.le_refl _)
    have hR := hB h (q + (2 ^ h - q)) (by omega)
    refine ⟨_, ⟨2 ^ h - q, rfl⟩, ((2 ^ h : Nat) : Int) - 1 - diagRun q (2 ^ h - q) v0, by omega, ?_, ?_⟩
    · by_cases hc : (h : Int) ≤ ((2 ^ h : Nat) : Int) - 1 - diagRun q (2 ^ h - q) v0
      · have := hd hc; omega
      · omega
    · rw [hrun]; unfold rowPos; omega
  · right
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; exact absurd hp0 hout
      · exact h0
    have hrun := pos_run c h P q X v0 hP hcA hX m (by omega) hpre
    have hd := dom m (by omega) hpre
    have hR := hB h (q + m) (by omega)
    have hlast := hpre (m - 1) (by omega)
    have hinc : diagRun q m v0 ≤ diagRun q (m - 1) v0 + h + 1 := by
      have e := diagRun_succ q (m - 1) v0
      rw [show m - 1 + 1 = m by omega] at e
      rw [e]
      have := s2_le_of_lt_pow h (diagRun q (m - 1) v0).toNat (by omega)
      unfold diagStep; omega
    have hge : ((2 ^ h : Nat) : Int) ≤ diagRun q m v0 := by
      apply Int.not_lt.mp
      intro hc
      have hneg : diagRun q m v0 < 0 := by omega
      have := hd (by omega)
      omega
    refine ⟨_, q + m, ⟨m, rfl⟩, by omega, by omega, diagRun q m v0 - ((2 ^ h : Nat) : Int), by omega,
      by omega, ?_⟩
    rw [hrun, rowPos_eq_neg]


theorem river_trans {a b c : Nat} (h1 : OnRiver a b) (h2 : OnRiver b c) : OnRiver a c := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨i + j, by rw [iter_add, hi, hj]⟩

/-- **Negative excursion.** From a negative entry `0 ≤ w ≤ h` at row `q ≥ 1`: a positive entry
    `0 ≤ y ≤ h` at a later row, or a relabelled negative entry `0 ≤ w ≤ h` at a later row (reached
    only after `(A − h)/(h + 1)` steps), or the run stays in `[0, A)` up to row `A`. -/
theorem neg_exc (c h P q X : Nat) (w0 : Int) (hP : s2 P = c) (hcA : c + 1 + h = 2 ^ h)
    (hhA4 : 4 * h ≤ 2 ^ h) (hq1 : 1 ≤ q) (hq : q ≤ 2 ^ h) (hw0 : 0 ≤ w0) (hw : w0 ≤ h)
    (hX : (X : Int) = rowNeg P (2 ^ h) q w0) :
    (∃ X' q', OnRiver X X' ∧ q < q' ∧ q' ≤ 2 ^ h ∧ ∃ y : Int, 0 ≤ y ∧ y ≤ h ∧
      (X' : Int) = rowPos P (2 ^ h) q' (((2 ^ h : Nat) : Int) - 1 - y)) ∨
    (∃ X' q', OnRiver X X' ∧ q < q' ∧ q' ≤ 2 ^ h ∧ 2 ^ h ≤ h + (q' + 1 - q) * (h + 1) ∧
      ∃ w : Int, 0 ≤ w ∧ w ≤ h ∧ (X' : Int) = rowNeg P (2 ^ h) q' w) ∨
    (∃ X', OnRiver X X' ∧
      (∀ j, j ≤ 2 ^ h - q → 0 ≤ diagRun (q - 1) j w0 ∧ diagRun (q - 1) j w0 < ((2 ^ h : Nat) : Int)) ∧
      (X' : Int) = rowNeg P (2 ^ h) (2 ^ h) (diagRun (q - 1) (2 ^ h - q) w0)) := by
  have hp0 : 0 ≤ diagRun (q - 1) 0 w0 ∧ diagRun (q - 1) 0 w0 < ((2 ^ h : Nat) : Int) := by
    show 0 ≤ w0 ∧ w0 < _; omega
  rcases first_exit (fun j => 0 ≤ diagRun (q - 1) j w0 ∧ diagRun (q - 1) j w0 < ((2 ^ h : Nat) : Int))
      (2 ^ h - q) with hall | ⟨m, hm, hpre, hout⟩
  · right; right
    have hrun := neg_run c h P q X w0 hP hcA hq1 hX (2 ^ h - q) (by omega) (fun j hj => hall j (by omega))
    rw [show q + (2 ^ h - q) = 2 ^ h by omega] at hrun
    exact ⟨_, ⟨2 ^ h - q, rfl⟩, hall, hrun⟩
  · have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; exact absurd hp0 hout
      · exact h0
    have hrun := neg_run c h P q X w0 hP hcA hq1 hX m (by omega) hpre
    have hlast := hpre (m - 1) (by omega)
    have e := diagRun_succ (q - 1) (m - 1) w0
    rw [show m - 1 + 1 = m by omega] at e
    have hsc := s2_le_of_lt_pow h (q - 1 + (m - 1)) (by omega)
    have hsw := s2_le_of_lt_pow h (diagRun (q - 1) (m - 1) w0).toNat (by omega)
    have hlo : 1 - (h : Int) ≤ diagRun (q - 1) m w0 := by rw [e]; unfold diagStep; omega
    have hhi : diagRun (q - 1) m w0 ≤ ((2 ^ h : Nat) : Int) + h := by rw [e]; unfold diagStep; omega
    rcases (show diagRun (q - 1) m w0 < 0 ∨ ((2 ^ h : Nat) : Int) ≤ diagRun (q - 1) m w0 by omega)
      with hneg | hbig
    · left
      refine ⟨_, q + m, ⟨m, rfl⟩, by omega, by omega, -1 - diagRun (q - 1) m w0, by omega, by omega, ?_⟩
      rw [hrun, rowPos_eq_neg]; congr 1; omega
    · right; left
      have hm2 : 2 ≤ m := by
        rcases (show m = 1 ∨ 2 ≤ m by omega) with h1 | h1
        · subst h1
          have hinc := diag_incr h (q - 1) w0 1 hpre
          omega
        · exact h1
      have hinc := diag_incr h (q - 1) w0 m hpre
      refine ⟨_, q + m - 1, ⟨m, rfl⟩, by omega, by omega, ?_, diagRun (q - 1) m w0 - ((2 ^ h : Nat) : Int),
        by omega, by omega, ?_⟩
      · rw [show q + m - 1 + 1 - q = m by omega]; omega
      · rw [hrun]
        have := rowNeg_relabel P (2 ^ h) (q + m - 1) (diagRun (q - 1) m w0)
        rw [show q + m - 1 + 1 = q + m by omega] at this
        exact this

/-- **General phase of the first interval** (strong induction on the rows left). From any entry,
    the orbit reaches row `A` positive and small, or the second interval's row 1 small, or its row 0
    with `y ≥ A/8 − 1` (eq. `cap` for early excursions, the late start for late ones). -/
theorem gen1 (k c h P B : Nat) (hh : h = 2 ^ k) (hP : s2 P = c) (hcA : c + 1 + h = 2 ^ h)
    (hB : RevBound 1 k B) (hBh : B + k + 2 ≤ h) (hhA4 : 4 * h ≤ 2 ^ h) (hk : 2 ≤ k) (h32 : 32 ≤ h)
    (hL : 2 * 2 ^ (6 * k + 3) ≤ 2 ^ h) (h3 : 8 * h ^ 3 ≤ 7 * 2 ^ h) :
    ∀ d q (X : Nat), 2 ^ h - q = d → q ≤ 2 ^ h →
      ((∃ y : Int, 0 ≤ y ∧ y ≤ h ∧ (X : Int) = rowPos P (2 ^ h) q (((2 ^ h : Nat) : Int) - 1 - y)) ∨
       (1 ≤ q ∧ ∃ w : Int, 0 ≤ w ∧ w ≤ h ∧ (X : Int) = rowNeg P (2 ^ h) q w)) →
      ∃ X', OnRiver X X' ∧
        ((∃ y : Int, 0 ≤ y ∧ y ≤ (h + B : Nat) ∧
            (X' : Int) = rowPos P (2 ^ h) (2 ^ h) (((2 ^ h : Nat) : Int) - 1 - y)) ∨
         (∃ w : Int, w < 0 ∧ -1 - w ≤ h ∧ (X' : Int) = rowNeg P (2 ^ h) (2 ^ h + 1) w) ∨
         (∃ w : Int, 0 ≤ w ∧ 8 * w ≤ 7 * ((2 ^ h : Nat) : Int) ∧
            (X' : Int) = rowNeg P (2 ^ h) (2 ^ h + 1) w)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro q X hd hq hentry
  rcases hentry with ⟨y, hy0, hy, hX⟩ | ⟨hq1, w0, hw0, hw, hX⟩
  · rcases pos_exc k c h P B q X y hh hP hcA hB hBh hhA4 hq hy0 hy hX with
      ⟨X', hr, y', h1, h2, h3'⟩ | ⟨X', q', hr, hqq, hq', w, hw0, hw, hX'⟩
    · exact ⟨X', hr, Or.inl ⟨y', h1, h2, h3'⟩⟩
    · obtain ⟨X'', hr', hout⟩ := ih (2 ^ h - q') (by omega) q' X' rfl hq'
        (Or.inr ⟨by omega, w, hw0, hw, hX'⟩)
      exact ⟨X'', river_trans hr hr', hout⟩
  · rcases neg_exc c h P q X w0 hP hcA hhA4 hq1 hq hw0 hw hX with
      ⟨X', q', hr, hqq, hq', y, hy0, hy, hX'⟩ | ⟨X', q', hr, hqq, hq', -, w, hw0', hw', hX'⟩ |
      ⟨X1, hr, hall, hX1⟩
    · obtain ⟨X'', hr', hout⟩ := ih (2 ^ h - q') (by omega) q' X' rfl hq' (Or.inl ⟨y, hy0, hy, hX'⟩)
      exact ⟨X'', river_trans hr hr', hout⟩
    · obtain ⟨X'', hr', hout⟩ := ih (2 ^ h - q') (by omega) q' X' rfl hq'
        (Or.inr ⟨by omega, w, hw0', hw', hX'⟩)
      exact ⟨X'', river_trans hr hr', hout⟩
    · -- the excursion persists to row `A`: one more step
      have hwA := hall (2 ^ h - q) (Nat.le_refl _)
      have hs1 : s2 (2 ^ h - 1) = h := by
        have := s2_compl h 0 (Nat.two_pow_pos h); rw [s2_zero] at this; simpa using this
      have hX2 := neg_step c h P (2 ^ h) X1 _ hP hcA (Nat.two_pow_pos h) (Nat.le_refl _) hwA.1 hwA.2 hX1
      have hu : diagStep (2 ^ h - 1) (diagRun (q - 1) (2 ^ h - q) w0) = diagRun (q - 1) (2 ^ h - q + 1) w0 := by
        rw [diagRun_succ, show q - 1 + (2 ^ h - q) = 2 ^ h - 1 by omega]
      rw [hu] at hX2
      have hr2 : OnRiver X (step X1) := river_trans hr ⟨1, rfl⟩
      have hsw := s2_le_of_lt_pow h (diagRun (q - 1) (2 ^ h - q) w0).toNat (by omega)
      have hue : diagRun (q - 1) (2 ^ h - q + 1) w0 =
          diagRun (q - 1) (2 ^ h - q) w0 + (s2 (diagRun (q - 1) (2 ^ h - q) w0).toNat : Int) + 1 - h := by
        rw [← hu]; unfold diagStep; rw [hs1]
      generalize hU : diagRun (q - 1) (2 ^ h - q + 1) w0 = u at hX2 hue
      rcases (show u < 0 ∨ ((2 ^ h : Nat) : Int) ≤ u ∨ (0 ≤ u ∧ u < ((2 ^ h : Nat) : Int)) by omega)
        with hneg | hbig | hin
      · exact ⟨_, hr2, Or.inr (Or.inl ⟨u, hneg, by omega, hX2⟩)⟩
      · -- `v_A = A`: relabel to row `A`, `y = −1`, and one more step
        have huA : u = ((2 ^ h : Nat) : Int) := by omega
        have hX3 : (step X1 : Int) = rowNeg P (2 ^ h) (2 ^ h) 0 := by
          rw [hX2, rowNeg_relabel, huA]; congr 1; omega
        have hX4 := neg_step c h P (2 ^ h) (step X1) 0 hP hcA (Nat.two_pow_pos h) (Nat.le_refl _)
          (by omega) (by omega) hX3
        have h0 : diagStep (2 ^ h - 1) 0 = 1 - h := by
          unfold diagStep; rw [hs1]; simp [s2_zero]
        rw [h0] at hX4
        exact ⟨_, river_trans hr2 ⟨1, rfl⟩, Or.inr (Or.inl ⟨1 - h, by omega, by omega, hX4⟩)⟩
      · refine ⟨_, hr2, Or.inr (Or.inr ⟨u, hin.1, ?_, hX2⟩)⟩
        by_cases hlate : 2 ^ (6 * k + 3) ≤ q - 1
        · have hdom := diag_dom_fwd h (q - 1) w0 hw (2 ^ h - q + 1) (fun j hj => (hall j (by omega)).1)
          have hlb := late_bound k (q - 1) hk hlate (2 ^ h - q + 1)
          rw [← hh] at hlb
          rw [hU] at hdom
          have : ((h ^ 3 : Nat) : Int) ≥ u := by omega
          omega
        · -- an early excursion covers `[A/2, A]`: Lemma 5
          have hA2 : 2 ^ h = 2 * (2 ^ h / 2) := by
            have : 2 ^ h = 2 * 2 ^ (h - 1) := by
              rw [show h = (h - 1) + 1 by omega, Nat.pow_succ]; simp; omega
            omega
          have key : ∀ j, j ≤ 2 ^ h / 2 → diagRun (2 ^ h / 2) j (diagRun (q - 1) (2 ^ h / 2 - (q - 1)) w0) =
              diagRun (q - 1) (2 ^ h / 2 - (q - 1) + j) w0 := by
            intro j _
            have e := diagRun_add (q - 1) (2 ^ h / 2 - (q - 1)) j w0
            rw [show q - 1 + (2 ^ h / 2 - (q - 1)) = 2 ^ h / 2 by omega] at e
            exact e.symm
          have hcap := cap_of h (diagRun (q - 1) (2 ^ h / 2 - (q - 1)) w0) (by omega) (fun j hj => by
            rw [key j hj]
            rcases Nat.lt_or_ge (2 ^ h / 2 - (q - 1) + j) (2 ^ h - q + 1) with hl | hl
            · exact hall _ (by omega)
            · rw [show 2 ^ h / 2 - (q - 1) + j = 2 ^ h - q + 1 by omega, hU]; exact hin)
          rw [key _ (Nat.le_refl _), show 2 ^ h / 2 - (q - 1) + 2 ^ h / 2 = 2 ^ h - q + 1 by omega,
            hU] at hcap
          exact hcap

end Cand
end DR
