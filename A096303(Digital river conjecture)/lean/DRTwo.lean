/-
  A096303 proof candidate, Section 5.1: the first two intervals. Rows of an interval whose prefix
  has digit sum `c`, where both branches follow eq. `diag`; positive and negative excursions;
  the strengthened late start; the general phases of the two intervals.
-/
import DRMid
import DRDiagChecks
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

/-- **General phase of the second interval**: from a late entry the orbit reaches the band
    (row `A`, `−h − 1 ≤ y ≤ h + B`). A late negative excursion persisting to row `A` is back at
    `≤ h` there by the one-step-early return. -/
theorem gen2 (k c h P B : Nat) (hh : h = 2 ^ k) (hP : s2 P = c) (hcA : c + 1 + h = 2 ^ h)
    (hB : RevBound 1 k B) (hBh : B + k + 2 ≤ h) (hhA4 : 4 * h ≤ 2 ^ h) (hk : 2 ≤ k) :
    ∀ d q (X : Nat), 2 ^ h - q = d → q ≤ 2 ^ h →
      ((2 ^ (6 * k + 3) ≤ q ∧ ∃ y : Int, 0 ≤ y ∧ y ≤ h ∧
          (X : Int) = rowPos P (2 ^ h) q (((2 ^ h : Nat) : Int) - 1 - y)) ∨
       (1 ≤ q ∧ 2 ^ (6 * k + 3) ≤ q - 1 ∧ ∃ w : Int, 0 ≤ w ∧ w ≤ h ∧ (X : Int) = rowNeg P (2 ^ h) q w)) →
      ∃ X', OnRiver X X' ∧
        ((∃ y : Int, 0 ≤ y ∧ y ≤ (h + B : Nat) ∧
            (X' : Int) = rowPos P (2 ^ h) (2 ^ h) (((2 ^ h : Nat) : Int) - 1 - y)) ∨
         (∃ w : Int, 0 ≤ w ∧ w ≤ h ∧ (X' : Int) = rowNeg P (2 ^ h) (2 ^ h) w)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro q X hd hq hentry
  rcases hentry with ⟨hlate, y, hy0, hy, hX⟩ | ⟨hq1, hlate, w0, hw0, hw, hX⟩
  · rcases pos_exc k c h P B q X y hh hP hcA hB hBh hhA4 hq hy0 hy hX with
      ⟨X', hr, y', h1, h2, h3'⟩ | ⟨X', q', hr, hqq, hq', w, hw0, hw, hX'⟩
    · exact ⟨X', hr, Or.inl ⟨y', h1, h2, h3'⟩⟩
    · obtain ⟨X'', hr', hout⟩ := ih (2 ^ h - q') (by omega) q' X' rfl hq'
        (Or.inr ⟨by omega, by omega, w, hw0, hw, hX'⟩)
      exact ⟨X'', river_trans hr hr', hout⟩
  · rcases neg_exc c h P q X w0 hP hcA hhA4 hq1 hq hw0 hw hX with
      ⟨X', q', hr, hqq, hq', y, hy0, hy, hX'⟩ | ⟨X', q', hr, hqq, hq', -, w, hw0', hw', hX'⟩ |
      ⟨X1, hr, hall, hX1⟩
    · obtain ⟨X'', hr', hout⟩ := ih (2 ^ h - q') (by omega) q' X' rfl hq'
        (Or.inl ⟨by omega, y, hy0, hy, hX'⟩)
      exact ⟨X'', river_trans hr hr', hout⟩
    · obtain ⟨X'', hr', hout⟩ := ih (2 ^ h - q') (by omega) q' X' rfl hq'
        (Or.inr ⟨by omega, by omega, w, hw0', hw', hX'⟩)
      exact ⟨X'', river_trans hr hr', hout⟩
    · have hdom := diag_dom_fwd h (q - 1) w0 hw (2 ^ h - q) (fun j hj => (hall j (by omega)).1)
      have hend := late_bound_end k (q - 1) h hk hlate (by omega)
      rw [← hh, show 2 ^ h - 1 - (q - 1) = 2 ^ h - q by omega] at hend
      rw [hend] at hdom
      exact ⟨X1, hr, Or.inr ⟨_, (hall _ (Nat.le_refl _)).1, hdom, hX1⟩⟩

/-- From a negative state at row `t + 1` (clock `t`) with `t ≤ w ≤ W` and the margin of Lemma 4,
    the run leaves `[0, A)` upward; after relabelling this is a late negative entry `≤ h`. -/
theorem neg_L4 (c h P t X W L0 : Nat) (w : Int) (hP : s2 P = c) (hcA : c + 1 + h = 2 ^ h)
    (ht : t + 1 ≤ 2 ^ h) (htw : (t : Int) ≤ w) (hwW : w ≤ W)
    (hmargin : t ≤ 56 ∨ (t : Int) + 16 ≤ w) (hsize : W + (L0 + 2) * (h + 1) ≤ 2 ^ h)
    (hX : (X : Int) = rowNeg P (2 ^ h) (t + 1) w) :
    ∃ X' q', OnRiver X X' ∧ q' ≤ 2 ^ h ∧ 1 ≤ q' ∧ L0 ≤ q' - 1 ∧ ∃ w' : Int, 0 ≤ w' ∧ w' ≤ h ∧
      (X' : Int) = rowNeg P (2 ^ h) q' w' := by
  have hwA : w < ((2 ^ h : Nat) : Int) := by
    have : 1 ≤ (L0 + 2) * (h + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  obtain ⟨n, hn, hex, hpre⟩ := return_of_margin h t w (by omega) htw hwA hmargin
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp only [diagRun] at hex; omega
    · exact h0
  have hrun := neg_run c h P (t + 1) X w hP hcA (by omega) hX n (by omega)
    (fun j hj => by rw [show t + 1 - 1 = t by omega]; exact hpre j hj)
  rw [show t + 1 - 1 = t by omega] at hrun
  have hlast := hpre (n - 1) (by omega)
  have e := diagRun_succ t (n - 1) w
  rw [show n - 1 + 1 = n by omega] at e
  have hsw := s2_le_of_lt_pow h (diagRun t (n - 1) w).toNat (by omega)
  have hhi : diagRun t n w ≤ ((2 ^ h : Nat) : Int) + h := by rw [e]; unfold diagStep; omega
  have hinc := diag_incr h t w n hpre
  have hlate : L0 + 2 ≤ n := by
    rcases Nat.lt_or_ge n (L0 + 2) with hl | hl
    · have := Nat.mul_le_mul_right (h + 1) (show n ≤ L0 + 2 by omega)
      have := Nat.mul_le_mul_right (h + 1) (show n + 1 ≤ L0 + 2 by omega)
      rw [Nat.succ_mul] at this
      omega
    · exact hl
  refine ⟨_, t + n, ⟨n, rfl⟩, by omega, by omega, by omega, diagRun t n w - ((2 ^ h : Nat) : Int),
    by omega, by omega, ?_⟩
  rw [hrun]
  have := rowNeg_relabel P (2 ^ h) (t + n) (diagRun t n w)
  rw [show t + n + 1 = t + 1 + n by omega] at this
  exact this


/-- One positive step written with the new coordinate `y' = F(y) + s(q) − h − 1`. -/
theorem pos_step_y (c h P q X : Nat) (y : Int) (hP : s2 P = c) (hcA : c + 1 + h = 2 ^ h)
    (hq : q < 2 ^ h) (hy0 : 0 ≤ y) (hy : y < ((2 ^ h : Nat) : Int))
    (hX : (X : Int) = rowPos P (2 ^ h) q (((2 ^ h : Nat) : Int) - 1 - y)) :
    (step X : Int) = rowNeg P (2 ^ h) (q + 1) (-1 - (y + (s2 y.toNat : Int) + s2 q - h - 1)) := by
  rw [pos_step c h P q X _ hP hcA hq (by omega) (by omega) hX, rowPos_eq_neg]
  congr 1
  unfold diagStep
  have := s2_compl h y.toNat (by omega)
  rw [show (((2 ^ h : Nat) : Int) - 1 - y).toNat = 2 ^ h - 1 - y.toNat by omega]
  omega

/-- Small positive starts in rows 0, 1 turn negative within two steps (rows `≤ 3`). -/
theorem small_neg (k c h P B q X : Nat) (y : Int) (hh : h = 2 ^ k) (hP : s2 P = c)
    (hcA : c + 1 + h = 2 ^ h) (hBh2 : B + 2 * k + 3 ≤ h) (hhA4 : 4 * h ≤ 2 ^ h) (hq : q ≤ 1)
    (hy0 : 0 ≤ y) (hy : y ≤ (h + B : Nat))
    (hX : (X : Int) = rowPos P (2 ^ h) q (((2 ^ h : Nat) : Int) - 1 - y)) :
    ∃ X' q', OnRiver X X' ∧ q < q' ∧ q' ≤ 3 ∧ ∃ w : Int, 0 ≤ w ∧ w ≤ h ∧
      (X' : Int) = rowNeg P (2 ^ h) q' w := by
  have h2k : 2 ^ (k + 1) = 2 * h := by rw [Nat.pow_succ, hh]; omega
  have hsq : ∀ r, r ≤ 2 → s2 r ≤ 1 := by
    intro r hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · rw [s2_zero]; omega
    · rw [s2_one]; exact Nat.le_refl _
    · have := s2_even 1; rw [s2_one] at this; simp at this; omega
  have hsy := s2_le_of_lt_pow (k + 1) y.toNat (by omega)
  have h1 := pos_step_y c h P q X y hP hcA (by omega) hy0 (by omega) hX
  have hq1 := hsq q (by omega)
  generalize hy1 : y + (s2 y.toNat : Int) + s2 q - h - 1 = y1 at h1
  by_cases hneg : y1 < 0
  · exact ⟨_, q + 1, ⟨1, rfl⟩, by omega, by omega, -1 - y1, by omega, by omega, h1⟩
  · have h1' : (step X : Int) = rowPos P (2 ^ h) (q + 1) (((2 ^ h : Nat) : Int) - 1 - y1) := by
      rw [h1, rowPos_eq_neg]; congr 1; omega
    have hsy1 := s2_le_of_lt_pow (k + 1) y1.toNat (by omega)
    have h2 := pos_step_y c h P (q + 1) (step X) y1 hP hcA (by omega) (by omega) (by omega) h1'
    have hq2 := hsq (q + 1) (by omega)
    refine ⟨_, q + 2, ⟨2, rfl⟩, by omega, by omega,
      -1 - (y1 + (s2 y1.toNat : Int) + s2 (q + 1) - h - 1), by omega, by omega, ?_⟩
    rw [show q + 2 = q + 1 + 1 by omega]
    exact h2

/-- **Early negative entries** (rows `≤ 3`, `0 ≤ w ≤ h`) of the second interval become late negative
    entries: Lemma 4 directly when `w ≥ i`, otherwise after the check `early`. -/
theorem early_to_late (c h P qe X L0 : Nat) (w : Int) (hP : s2 P = c) (hcA : c + 1 + h = 2 ^ h)
    (h256 : 256 ≤ h) (hsize : 110 * (h + 1) + (L0 + 2) * (h + 1) ≤ 2 ^ h)
    (hq1 : 1 ≤ qe) (hq3 : qe ≤ 3) (hw0 : 0 ≤ w) (hw : w ≤ h)
    (hX : (X : Int) = rowNeg P (2 ^ h) qe w) :
    ∃ X' q', OnRiver X X' ∧ q' ≤ 2 ^ h ∧ 1 ≤ q' ∧ L0 ≤ q' - 1 ∧ ∃ w' : Int, 0 ≤ w' ∧ w' ≤ h ∧
      (X' : Int) = rowNeg P (2 ^ h) q' w' := by
  have hhW : h + (L0 + 2) * (h + 1) ≤ 2 ^ h := by omega
  obtain ⟨i, rfl⟩ : ∃ i, qe = i + 1 := ⟨qe - 1, by omega⟩
  by_cases hwi : (i : Int) ≤ w
  · exact neg_L4 c h P i X h L0 w hP hcA (by omega) hwi hw (Or.inl (by omega)) hhW hX
  · -- `w < i ≤ 2`: the check `early`
    have hw' : w = ((w.toNat : Nat) : Int) := by omega
    obtain ⟨n, hn, hpre, hex⟩ := early_all i w.toNat (by omega) (by omega) (by omega)
    rw [← hw'] at hpre hex
    have hrun := neg_run c h P (i + 1) X w hP hcA (by omega) hX n (by omega)
      (fun j hj => by rw [show i + 1 - 1 = i by omega]; have := hpre j hj; omega)
    rw [show i + 1 - 1 = i by omega] at hrun
    have hinc := diag_incr h i w n (fun j hj => by have := hpre j hj; omega)
    have hnh : n * (h + 1) ≤ 109 * (h + 1) := Nat.mul_le_mul_right _ (by omega)
    rcases hex with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
    · -- `−6 ≤ v < 0`: positive `y ≤ 5`, then one step to a negative state with margin 16
      have hX1 : (iter step n X : Int) = rowPos P (2 ^ h) (i + 1 + n)
          (((2 ^ h : Nat) : Int) - 1 - (-1 - diagRun i n w)) := by
        rw [hrun, rowPos_eq_neg]; congr 1; omega
      have hst := pos_step_y c h P (i + 1 + n) _ _ hP hcA (by omega) (by omega) (by omega) hX1
      have hsy := s2_le_of_lt_pow 3 (-1 - diagRun i n w).toNat (by omega)
      have hsr := s2_le_of_lt_pow 7 (i + 1 + n) (by omega)
      obtain ⟨X', q', hr, hq', hq1', hL, w', hw0', hw', hX'⟩ := neg_L4 c h P (i + 1 + n) _ h L0 _ hP hcA
        (by omega) (by omega) (by omega) (Or.inr (by omega)) hhW hst
      exact ⟨X', q', river_trans ⟨n + 1, by rw [iter_succ']⟩ hr, hq', hq1', hL, w', hw0', hw', hX'⟩
    · -- a checkpoint at a clock `< 56`: Lemma 4
      obtain ⟨X', q', hr, hq', hq1', hL, w', hw0', hw', hX'⟩ := neg_L4 c h P (i + n) (iter step n X)
        (110 * (h + 1)) L0 (diagRun i n w) hP hcA (by omega) (by omega) (by omega) (Or.inl (by omega)) hsize
        (by rw [hrun, show i + 1 + n = i + n + 1 by omega])
      exact ⟨X', q', river_trans ⟨n, rfl⟩ hr, hq', hq1', hL, w', hw0', hw', hX'⟩


/-- Lemma 4 on a positive run from row `q ≤ 56`: the first negative entry `0 ≤ w ≤ h`, with the
    number of rows bounded below by the increments. -/
theorem pos_L4 (c h P q X : Nat) (v : Int) (hP : s2 P = c) (hcA : c + 1 + h = 2 ^ h)
    (hq : q ≤ 56) (hqA : q < 2 ^ h) (hqv : (q : Int) ≤ v) (hv : v < ((2 ^ h : Nat) : Int))
    (hX : (X : Int) = rowPos P (2 ^ h) q v) :
    ∃ X' q', OnRiver X X' ∧ q < q' ∧ q' ≤ 2 ^ h ∧
      ((2 ^ h : Nat) : Int) ≤ v + (((q' - q) * (h + 1) : Nat) : Int) ∧
      ∃ w : Int, 0 ≤ w ∧ w ≤ h ∧ (X' : Int) = rowNeg P (2 ^ h) q' w := by
  obtain ⟨n, hn, hex, hpre⟩ := return_of_margin h q v hqA hqv hv (Or.inl hq)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp only [diagRun] at hex; omega
    · exact h0
  have hrun := pos_run c h P q X v hP hcA hX n (by omega) hpre
  have hlast := hpre (n - 1) (by omega)
  have e := diagRun_succ q (n - 1) v
  rw [show n - 1 + 1 = n by omega] at e
  have hsw := s2_le_of_lt_pow h (diagRun q (n - 1) v).toNat (by omega)
  have hhi : diagRun q n v ≤ ((2 ^ h : Nat) : Int) + h := by rw [e]; unfold diagStep; omega
  have hinc := diag_incr h q v n hpre
  refine ⟨_, q + n, ⟨n, rfl⟩, by omega, by omega, ?_, diagRun q n v - ((2 ^ h : Nat) : Int),
    by omega, by omega, ?_⟩
  · rw [show q + n - q = n by omega]; omega
  · rw [hrun, rowPos_eq_neg]

/-- **First interval.** From the entry `P·A² + e`, `0 ≤ e ≤ 2c`, the three outcomes of `gen1`. -/
theorem first_out (k c h P B X e : Nat) (hh : h = 2 ^ k) (hP : s2 P = c) (hcA : c + 1 + h = 2 ^ h)
    (hB : RevBound 1 k B) (hBh : B + k + 2 ≤ h) (hhA4 : 4 * h ≤ 2 ^ h) (hk : 2 ≤ k) (h32 : 32 ≤ h)
    (hL : 2 * 2 ^ (6 * k + 3) ≤ 2 ^ h) (h3 : 8 * h ^ 3 ≤ 7 * 2 ^ h)
    (he : e ≤ 2 * c) (hX : X = P * 2 ^ h * 2 ^ h + e) :
    ∃ X', OnRiver X X' ∧
      ((∃ y : Int, 0 ≤ y ∧ y ≤ (h + B : Nat) ∧
          (X' : Int) = rowPos P (2 ^ h) (2 ^ h) (((2 ^ h : Nat) : Int) - 1 - y)) ∨
       (∃ w : Int, w < 0 ∧ -1 - w ≤ h ∧ (X' : Int) = rowNeg P (2 ^ h) (2 ^ h + 1) w) ∨
       (∃ w : Int, 0 ≤ w ∧ 8 * w ≤ 7 * ((2 ^ h : Nat) : Int) ∧
          (X' : Int) = rowNeg P (2 ^ h) (2 ^ h + 1) w)) := by
  have hstart : ∃ q : Nat, q ≤ 1 ∧ ∃ v : Int, (q : Int) ≤ v ∧ v < ((2 ^ h : Nat) : Int) ∧
      (X : Int) = rowPos P (2 ^ h) q v := by
    by_cases heA : e < 2 ^ h
    · exact ⟨0, by omega, ((2 ^ h : Nat) : Int) - 1 - e, by omega, by omega, by
        unfold rowPos; rw [hX, Nat.zero_mul, Nat.add_zero]; omega⟩
    · exact ⟨1, by omega, ((2 ^ h : Nat) : Int) - 1 - (e - 2 ^ h : Nat), by omega, by omega, by
        unfold rowPos; rw [hX, Nat.one_mul]; omega⟩
  obtain ⟨q, hq, v, hqv, hv, hX0⟩ := hstart
  obtain ⟨X1, q1, hr, hqq, hq1, -, w, hw0, hw, hX1⟩ := pos_L4 c h P q X v hP hcA (by omega)
    (by omega) hqv hv hX0
  obtain ⟨X2, hr2, hout⟩ := gen1 k c h P B hh hP hcA hB hBh hhA4 hk h32 hL h3 (2 ^ h - q1) q1 X1 rfl hq1
    (Or.inr ⟨by omega, w, hw0, hw, hX1⟩)
  exact ⟨X2, river_trans hr hr2, hout⟩

/-- **Second interval.** From its three possible starts the orbit reaches the band. -/
theorem second_band (k c h P B X : Nat) (hh : h = 2 ^ k) (hP : s2 P = c) (hcA : c + 1 + h = 2 ^ h)
    (hB : RevBound 1 k B) (hBh : B + k + 2 ≤ h) (hBh2 : B + 2 * k + 3 ≤ h) (hhA4 : 4 * h ≤ 2 ^ h)
    (hk : 2 ≤ k) (h256 : 256 ≤ h)
    (hsize : 110 * (h + 1) + (2 ^ (6 * k + 3) + 2) * (h + 1) ≤ 2 ^ h)
    (hsize8 : 8 * ((2 ^ (6 * k + 3) + 2) * (h + 1)) ≤ 2 ^ h)
    (hstart : (∃ v : Int, 0 ≤ v ∧ 8 * v ≤ 7 * ((2 ^ h : Nat) : Int) ∧ (X : Int) = rowPos P (2 ^ h) 0 v) ∨
      (∃ q, q ≤ 1 ∧ ∃ y : Int, 0 ≤ y ∧ y ≤ (h + B : Nat) ∧
        (X : Int) = rowPos P (2 ^ h) q (((2 ^ h : Nat) : Int) - 1 - y))) :
    ∃ X', OnRiver X X' ∧
      ((∃ y : Int, 0 ≤ y ∧ y ≤ (h + B : Nat) ∧
          (X' : Int) = rowPos P (2 ^ h) (2 ^ h) (((2 ^ h : Nat) : Int) - 1 - y)) ∨
       (∃ w : Int, 0 ≤ w ∧ w ≤ h ∧ (X' : Int) = rowNeg P (2 ^ h) (2 ^ h) w)) := by
  rcases hstart with ⟨v, hv0, hv8, hX⟩ | ⟨q, hq, y, hy0, hy, hX⟩
  · obtain ⟨X1, q1, hr, hqq, hq1, hinc, w, hw0, hw, hX1⟩ := pos_L4 c h P 0 X v hP hcA (by omega)
      (Nat.two_pow_pos h) (by omega) (by omega) hX
    have hlate : 2 ^ (6 * k + 3) + 2 ≤ q1 := by
      rcases Nat.lt_or_ge q1 (2 ^ (6 * k + 3) + 2) with hl | hl
      · have := Nat.mul_le_mul_right (h + 1) (show q1 - 0 ≤ 2 ^ (6 * k + 3) + 2 by omega)
        have := Nat.mul_le_mul_right (h + 1) (show q1 - 0 + 1 ≤ 2 ^ (6 * k + 3) + 2 by omega)
        rw [Nat.succ_mul] at this
        omega
      · exact hl
    obtain ⟨X2, hr2, hout⟩ := gen2 k c h P B hh hP hcA hB hBh hhA4 hk (2 ^ h - q1) q1 X1 rfl hq1
      (Or.inr ⟨by omega, by omega, w, hw0, hw, hX1⟩)
    exact ⟨X2, river_trans hr hr2, hout⟩
  · obtain ⟨X1, qe, hr, hqq, hqe, w, hw0, hw, hX1⟩ := small_neg k c h P B q X y hh hP hcA hBh2 hhA4 hq hy0
      hy hX
    obtain ⟨X2, q2, hr2, hq2, hq21, hL, w2, hw20, hw2, hX2⟩ := early_to_late c h P qe X1 (2 ^ (6 * k + 3))
      w hP hcA h256 hsize (by omega) hqe hw0 hw hX1
    obtain ⟨X3, hr3, hout⟩ := gen2 k c h P B hh hP hcA hB hBh hhA4 hk (2 ^ h - q2) q2 X2 rfl hq2
      (Or.inr ⟨hq21, hL, w2, hw20, hw2, hX2⟩)
    exact ⟨X3, river_trans hr (river_trans hr2 hr3), hout⟩


/-- Every orbit starting in `[1, N]` reaches `N + [0, S]` when digit sums below `N` are `≤ S`. -/
theorem entry_reach (N S : Nat) (hS : 1 ≤ S) (hs : ∀ z, z < N → s2 z ≤ S) :
    ∀ d x, N - x = d → 1 ≤ x → x ≤ N → ∃ e, e ≤ S ∧ OnRiver x (N + e) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro x hd hx1 hxN
  rcases Nat.lt_or_ge x N with hlt | hge
  · have h1 := s2_pos x hx1
    have h2 := hs x hlt
    by_cases hy : N ≤ step x
    · refine ⟨step x - N, by unfold step at hy ⊢; omega, ⟨1, ?_⟩⟩
      show step x = N + (step x - N); omega
    · obtain ⟨e, he, hr⟩ := ih (N - step x) (by unfold step at hy ⊢; omega) (step x) rfl
        (by unfold step; omega) (by omega)
      exact ⟨e, he, river_trans ⟨1, rfl⟩ hr⟩
  · exact ⟨0, by omega, ⟨0, by show x = N + 0; omega⟩⟩

/-- **§5.1, generic form.** With `h = 2^k`, `A = 2^h`, `c + 1 + h = A`, `a + 1 = 2^(c−1)`,
    `N = (4a + 1)·A²` and `R₁(k) ≤ B ≤ 2k`: every orbit from `[1, N]` visits
    `(4a + 3)·A² + y₀` with `−h − 1 ≤ y₀ ≤ h + B`. -/
theorem two_common (k c a B : Nat) (hk : 10 ≤ k) (hcA : c + 1 + 2 ^ k = 2 ^ 2 ^ k)
    (ha : a + 1 = 2 ^ (c - 1)) (hB : RevBound 1 k B) (hB2 : B ≤ 2 * k) :
    ∀ x, 1 ≤ x → x ≤ (4 * a + 1) * 2 ^ 2 ^ k * 2 ^ 2 ^ k →
      ∃ X', OnRiver x X' ∧
        (((4 * a + 3) * 2 ^ 2 ^ k * 2 ^ 2 ^ k : Nat) : Int) - ((2 ^ k : Nat) : Int) - 1 ≤ X' ∧
        (X' : Int) ≤ (((4 * a + 3) * 2 ^ 2 ^ k * 2 ^ 2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) + B := by
  have hlk := lin_le_pow k hk
  generalize hh : 2 ^ k = h at hcA hlk ⊢
  have hlh := lin_le_pow h (by omega)
  generalize hA : 2 ^ h = A at hcA hlh ⊢
  have hh' := hh.symm
  have hc1 : 2 * h + 2 ≤ c := by omega
  -- digit sums of the prefixes
  have hsa : s2 a = c - 1 := by
    have := s2_compl (c - 1) 0 (Nat.two_pow_pos _)
    rw [s2_zero, show 2 ^ (c - 1) - 1 - 0 = a by omega] at this; omega
  have hP1 : s2 (4 * a + 1) = c := by
    rw [show 4 * a + 1 = 2 * (2 * a) + 1 by omega, s2_odd, s2_even]; omega
  have hP2 : s2 (4 * a + 2) = c := by
    rw [show 4 * a + 2 = 2 * (2 * a + 1) by omega, s2_even, s2_odd]; omega
  -- sizes
  have pw := fun (x y : Nat) (hxy : x ≤ y) => Nat.pow_le_pow_right (show 0 < 2 by decide) hxy
  have hpk : 2 ^ (k + 1) = 2 * h := by rw [Nat.pow_succ, hh]; omega
  have hp1 : ∀ n, 2 ^ (n + 1) = 2 * 2 ^ n := fun n => by rw [Nat.pow_succ]; omega
  have h256 : 256 ≤ h := by have := pw 10 k (by omega); rw [hh] at this; omega
  have hL : 2 * 2 ^ (6 * k + 3) ≤ A := by
    have := pw (6 * k + 4) h (by omega)
    rw [hp1 (6 * k + 3), hA] at this; exact this
  have h3 : 8 * h ^ 3 ≤ 7 * A := by
    have e : 8 * h ^ 3 = 2 ^ (3 * k + 3) := by
      rw [← hh, ← Nat.pow_mul, show 3 * k + 3 = 3 + k * 3 by omega, Nat.pow_add]
    have := pw (3 * k + 3) h (by omega)
    rw [hA] at this; omega
  have hLh : (2 ^ (6 * k + 3) + 2) * (h + 1) ≤ 4 * 2 ^ (7 * k + 3) := by
    have e : 2 ^ (6 * k + 3) * h = 2 ^ (7 * k + 3) := by
      rw [← hh, ← Nat.pow_add, show 6 * k + 3 + k = 7 * k + 3 by omega]
    have hge : 2 ^ (6 * k + 3) + 2 ≤ 2 * 2 ^ (6 * k + 3) := by
      have := pw 1 (6 * k + 3) (by omega); simp at this; omega
    have := Nat.mul_le_mul hge (show h + 1 ≤ 2 * h by omega)
    have e2 : 2 * 2 ^ (6 * k + 3) * (2 * h) = 4 * (2 ^ (6 * k + 3) * h) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ (6 * k + 3)), ← Nat.mul_assoc]
    rw [e2, e] at this
    exact this
  have h7 : 64 * 2 ^ (7 * k + 3) ≤ A := by
    have e : 2 ^ (7 * k + 9) = 2 ^ 6 * 2 ^ (7 * k + 3) := by
      rw [← Nat.pow_add, show 6 + (7 * k + 3) = 7 * k + 9 by omega]
    have := pw (7 * k + 9) h (by omega)
    have : 2 ^ 6 = 64 := rfl
    omega
  have h110 : 110 * (h + 1) ≤ 2 ^ (7 * k + 3) := by
    have := pw (k + 8) (7 * k + 3) (by omega)
    rw [Nat.pow_add, hh] at this
    have : 2 ^ 8 = 256 := rfl
    omega
  have hsize : 110 * (h + 1) + (2 ^ (6 * k + 3) + 2) * (h + 1) ≤ A := by omega
  have hsize8 : 8 * ((2 ^ (6 * k + 3) + 2) * (h + 1)) ≤ A := by omega
  -- entry into the first interval
  have hNlt : (4 * a + 1) * A * A < 2 ^ (c + 1 + 2 * h) := by
    have e : 2 ^ (c + 1 + 2 * h) = 2 ^ (c + 1) * A * A := by
      rw [Nat.pow_add, Nat.pow_add, ← hA, Nat.two_mul, Nat.pow_add]; simp only [Nat.mul_assoc]
    rw [e]
    have : 4 * a + 1 < 2 ^ (c + 1) := by
      have : 2 ^ (c + 1) = 4 * 2 ^ (c - 1) := by
        rw [show c + 1 = 2 + (c - 1) by omega, Nat.pow_add]
      omega
    have hA0 : 0 < A := by rw [← hA]; exact Nat.two_pow_pos _
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right this hA0) hA0
  intro x hx1 hxN
  obtain ⟨e, he, hr0⟩ := entry_reach ((4 * a + 1) * A * A) (2 * c) (by omega) (fun z hz => by
    have := s2_le_of_lt_pow (c + 1 + 2 * h) z (Nat.lt_trans hz hNlt); omega) _ x rfl hx1 hxN
  rw [← hA] at *
  obtain ⟨X1, hr1, hout1⟩ := first_out k c h (4 * a + 1) B _ e hh' hP1 (by rw [hA]; omega) hB (by omega)
    (by rw [hA]; omega) (by omega) (by omega) (by rw [hA]; exact hL) (by rw [hA]; exact h3) he rfl
  -- the second interval: `P₂ = 4a + 2`
  have hb0 : ((4 * a + 1) * 2 ^ h * 2 ^ h + 2 ^ h * 2 ^ h : Nat) =
      (4 * a + 2) * 2 ^ h * 2 ^ h + 0 * 2 ^ h := by
    generalize 2 ^ h = M
    rw [show 4 * a + 2 = 4 * a + 1 + 1 by omega]
    simp only [Nat.add_mul, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  have hb1 : ((4 * a + 1) * 2 ^ h * 2 ^ h + (2 ^ h + 1) * 2 ^ h : Nat) =
      (4 * a + 2) * 2 ^ h * 2 ^ h + 1 * 2 ^ h := by
    generalize 2 ^ h = M
    rw [show 4 * a + 2 = 4 * a + 1 + 1 by omega]
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  have hstart : (∃ v : Int, 0 ≤ v ∧ 8 * v ≤ 7 * ((2 ^ h : Nat) : Int) ∧
        (X1 : Int) = rowPos (4 * a + 2) (2 ^ h) 0 v) ∨
      (∃ q, q ≤ 1 ∧ ∃ y : Int, 0 ≤ y ∧ y ≤ (h + B : Nat) ∧
        (X1 : Int) = rowPos (4 * a + 2) (2 ^ h) q (((2 ^ h : Nat) : Int) - 1 - y)) := by
    rcases hout1 with ⟨y, hy0, hy, hX⟩ | ⟨w, hw0, hw, hX⟩ | ⟨w, hw0, hw, hX⟩
    · right; refine ⟨0, by omega, y, hy0, hy, ?_⟩
      rw [hX]; unfold rowPos; rw [hb0]
    · right; refine ⟨1, by omega, -1 - w, by omega, by omega, ?_⟩
      rw [hX]; unfold rowPos rowNeg; rw [hb1]; omega
    · left; refine ⟨w, hw0, hw, ?_⟩
      rw [hX]; unfold rowPos rowNeg; rw [hb1, Nat.one_mul, Nat.zero_mul, Nat.add_zero]; push_cast; omega
  obtain ⟨X2, hr2, hout2⟩ := second_band k c h (4 * a + 2) B X1 hh' hP2 (by rw [hA]; omega) hB (by omega)
    (by omega) (by rw [hA]; omega) (by omega) h256 (by rw [hA]; exact hsize) (by rw [hA]; exact hsize8) hstart
  refine ⟨X2, river_trans hr0 (river_trans hr1 hr2), ?_⟩
  have h3A : ((4 * a + 3) * 2 ^ h * 2 ^ h : Nat) = (4 * a + 2) * 2 ^ h * 2 ^ h + 2 ^ h * 2 ^ h := by
    rw [show 4 * a + 3 = (4 * a + 2) + 1 by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  rcases hout2 with ⟨y, hy0, hy, hX⟩ | ⟨w, hw0, hw, hX⟩
  · rw [hX]; unfold rowPos; rw [h3A]; omega
  · rw [hX]; unfold rowNeg; rw [h3A]; omega

end Cand
end DR
