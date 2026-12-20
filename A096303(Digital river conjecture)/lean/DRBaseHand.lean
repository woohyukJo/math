/-
  A096303, round 3 §§10–11: the base scale `K = 4096` (`k = 12`) by hand.

  Write `V = 4095 − y`. On the clocks `t = 3K − n` and `t = 2K − n` (`0 ≤ n < K`) the cost is
  `s(t − 1) = 13 − s(n)`, so inside (`0 ≤ y < K`) eq. `signed` is eq. `diag` in `V`
  (`stepA_in`); a negative state comes back at once with `V = F(−1 − y) + 13 − s(n)`
  (`stepA_neg`); above `K` the excess `z = y − K` follows `z' = F(z) − 12 + s(n)` (`stepA_hi`).
  On `t = K − n` the cost is `12 − s(n)` (eq. (3) of round 3).

  * `lateA` (round 3 §5, last paragraph): a re-entry `V ≤ 30` at a clock `≥ 264` stays below the
    envelope `Env` (floor 30 up to clock 512, then `Z₃₆`), which is `≤ 68` and `= 36` at `K`.
  * `firstA` (§10, first interval): at `t = 2K`, `y = −1` or `V ≤ 2061` (`cap_4096`).
  * `secondA` (§10, second interval): at `t = K`, `y = −1` or `V ≤ 36` (checkpoint, Lemma 4,
    and the fact that the escape is late).
  * `phaseB` (§11): the two bounds `w ≤ W`, `z ≤ Z` compress to `−5 ≤ z ≤ 5` at clock 1930,
    and the five steps of round 3 §1 (`R3.at1930`) give `y = 4097` at `t = 2161`.

  The finite facts used are short bound sequences evaluated in the kernel (`decide +kernel`):
  the envelope (248 steps), the line from 2061 (264 steps), 25 orbits from above `K`, and the
  pair `(W, Z)` (1934 steps).
-/
import DRDescent

namespace DR
namespace Cand

/-! ## Round 3 §1: the five local steps (from `round3/Fold.lean`) -/

namespace R3

def fold (s : Nat → Nat) (x : Int) : Int :=
  if x < 0 then x + 6 - (s (-1-x).toNat : Int)
  else x - 5 + (s x.toNat : Int)

def pair (f : Int → Int) (x : Int) := f (f x) + 1

def hole (x : Int) : Prop :=
  -5 ≤ x ∧ x ≤ 5 ∧ x ≠ -4 ∧ x ≠ -1 ∧ x ≠ 1 ∧ x ≠ 4

def target (x : Int) : Prop := x = -4 ∨ x = 3 ∨ x = 4

theorem collapse (f : Int → Int)
    (gap : ∀ x, -5 ≤ x → x ≤ 5 → hole (f x))
    (left : ∀ x, -5 ≤ x → x ≤ 5 → f x = -3 → x = 1)
    (right : ∀ x, -5 ≤ x → x ≤ 5 → f x = 5 → x = -1)
    (zero : ∀ x, target x → f x = 0) (origin : f 0 = -5)
    (unit : ∀ x, x = -1 ∨ x = 1 → pair f x = 3)
    (x : Int) (lo : -5 ≤ x) (hi : x ≤ 5) :
    f (pair f (pair f x)) + 1 = 1 := by
  have h := gap x lo hi
  have g := gap (f x) h.1 h.2.1
  have l := left (f x) h.1 h.2.1
  have r := right (f x) h.1 h.2.1
  have image : target (pair f x) ∨ pair f x = -1 ∨ pair f x = 1 := by
    unfold pair target
    unfold hole at h g
    omega
  have trapped : target (pair f (pair f x)) := by
    rcases image with a | a
    · left
      change f (f (pair f x)) + 1 = -4
      rw [zero _ a, origin]; rfl
    · exact Or.inr (Or.inl (unit _ a))
  rw [zero _ trapped]; rfl

theorem digit (n : Nat) (hn : n ≤ 5) :
    s2 n = n % 2 + (if n < 2 then 0 else 1) := by
  have one : s2 1 = 1 := by have h := s2_odd 0; rw [s2_zero] at h; exact h
  have two : s2 2 = 1 := by have h := s2_even 1; rw [one] at h; exact h
  have high : s2 (n/2) = if n < 2 then 0 else 1 := by
    split
    · rw [show n/2 = 0 by omega, s2_zero]
    · rcases (show n/2 = 1 ∨ n/2 = 2 by omega) with h | h
      · rw [h, one]
      · rw [h, two]
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h | h
  · have e := s2_even (n/2); rw [← h] at e; omega
  · have e := s2_odd (n/2); rw [← h] at e; omega

theorem merge (x : Int) (lo : -5 ≤ x) (hi : x ≤ 5) :
    fold s2 (pair (fold s2) (pair (fold s2) x)) + 1 = 1 := by
  have small (y : Int) (a : -5 ≤ y) (b : y ≤ 5) :
      hole (fold s2 y) ∧ (fold s2 y = -3 → y = 1) ∧
      (fold s2 y = 5 → y = -1) ∧ (target y → fold s2 y = 0) := by
    unfold fold hole target
    split
    · rw [digit (-1-y).toNat (by omega)]
      split <;> omega
    · rw [digit y.toNat (by omega)]
      split <;> omega
  apply collapse (fold s2) (fun y a b => (small y a b).1)
    (fun y a b => (small y a b).2.1) (fun y a b => (small y a b).2.2.1)
    _ _ _ x lo hi
  · intro y hy
    exact (small y (by unfold target at hy; omega) (by unfold target at hy; omega)).2.2.2 hy
  · change (0 : Int) - 5 + (s2 0 : Int) = -5
    rw [s2_zero]; rfl
  · have a : fold s2 (-1) = 5 := by
      change (-1 : Int) + 6 - (s2 0 : Int) = 5
      rw [s2_zero]; rfl
    have b : fold s2 1 = -3 := by
      change (1 : Int) - 5 + (s2 1 : Int) = -3
      rw [digit 1 (by omega)]; rfl
    have c : fold s2 5 = 2 := by
      change (5 : Int) - 5 + (s2 5 : Int) = 2
      rw [digit 5 (by omega)]; rfl
    have d : fold s2 (-3) = 2 := by
      change (-3 : Int) + 6 - (s2 2 : Int) = 2
      rw [digit 2 (by omega)]; rfl
    intro y hy
    unfold pair
    rcases hy with rfl | rfl
    · rw [a, c]; rfl
    · rw [b, d]; rfl

/-- Eq. (3) of round 3 at clock `n`. -/
def step (n : Nat) (x : Int) : Int :=
  if x < 0 then x - (s2 (-1-x).toNat : Int) + s2 n
  else x + (s2 x.toNat : Int) - 11 + s2 n

def five (n : Nat) (x : Int) : Int :=
  step (n+4) (step (n+3) (step (n+2) (step (n+1) (step n x))))

theorem translate (n : Nat) (x : Int) :
    step n x = fold s2 x + ((s2 n : Int) - 6) := by
  unfold step fold
  split <;> omega

theorem clock (q : Nat) (hq : s2 q = 5) :
    s2 (8*q+2) = 6 ∧ s2 (8*q+3) = 7 ∧ s2 (8*q+4) = 6 ∧
    s2 (8*q+5) = 7 ∧ s2 (8*q+6) = 7 := by
  have a := s2_even q
  have b := s2_odd q
  have c := s2_odd (2*q)
  have d := s2_even (2*q+1)
  have e := s2_odd (2*q+1)
  have f := s2_even (2*(2*q)+1)
  have g := s2_odd (2*(2*q)+1)
  have h := s2_even (2*(2*q+1))
  have i := s2_odd (2*(2*q+1))
  have j := s2_even (2*(2*q+1)+1)
  rw [show 8*q+2 = 2*(2*(2*q)+1) by omega, show 8*q+3 = 2*(2*(2*q)+1)+1 by omega,
      show 8*q+4 = 2*(2*(2*q+1)) by omega, show 8*q+5 = 2*(2*(2*q+1))+1 by omega,
      show 8*q+6 = 2*(2*(2*q+1)+1) by omega]
  omega

theorem aligned (q : Nat) (hq : s2 q = 5) (x : Int) (lo : -5 ≤ x) (hi : x ≤ 5) :
    five (8*q+2) x = 1 := by
  obtain ⟨a,b,c,d,e⟩ := clock q hq
  unfold five
  simp only [translate, Nat.add_assoc]
  change fold s2 (fold s2 (fold s2 (fold s2 (fold s2 x + ((s2 (8*q+2) : Int)-6)) +
      ((s2 (8*q+3) : Int)-6)) + ((s2 (8*q+4) : Int)-6)) + ((s2 (8*q+5) : Int)-6)) +
      ((s2 (8*q+6) : Int)-6) = 1
  rw [a,b,c,d,e]
  simp only [show ((6 : Nat) : Int) - 6 = 0 by rfl, Int.add_zero]
  exact merge x lo hi

theorem at1930 (x : Int) (lo : -5 ≤ x) (hi : x ≤ 5) : five 1930 x = 1 :=
  aligned 241 (s2_val 241 5 (by decide +kernel)) x lo hi

end R3

/-! ## Digit facts and eq. `signed` at `K = 4096` -/

theorem pow12 : (2 : Nat) ^ 12 = 4096 := rfl

theorem s2_c12 (y : Int) (h0 : 0 ≤ y) (h1 : y < 4096) : s2 y.toNat + s2 (4095 - y).toNat = 12 := by
  have h := s2_compl 12 (4095 - y).toNat (by rw [pow12]; omega)
  rw [pow12, show 4096 - 1 - (4095 - y).toNat = y.toNat by omega] at h
  omega

theorem s2_hi12 (y : Int) (h0 : 4096 ≤ y) (h1 : y < 8192) : s2 y.toNat = 1 + s2 (y - 4096).toNat := by
  rw [show y.toNat = 2 ^ 12 + (y - 4096).toNat by rw [pow12]; omega]
  exact s2_add_pow 12 _ (by rw [pow12]; omega)

theorem s2_lt11 (w : Int) (h0 : 0 ≤ w) (h1 : w < 2048) : s2 w.toNat ≤ 11 :=
  s2_le_of_lt_pow 11 _ (by rw [show (2 : Nat) ^ 11 = 2048 from rfl]; omega)

theorem ss_nonneg (t : Nat) (y : Int) (h : 0 ≤ y) :
    signedStep 4096 0 t y = y + s2 y.toNat - s2 (t - 1) := by
  unfold signedStep; rw [if_pos h]

theorem ss_neg (t : Nat) (y : Int) (h : y < 0) :
    signedStep 4096 0 t y = y + ((4096 : Nat) : Int) - s2 (-1 - y).toNat - s2 (t - 1) := by
  unfold signedStep; rw [if_neg (by omega), Nat.add_zero]

/-- `F(w) ≤ 14` for `0 ≤ w ≤ 12`. -/
theorem F_le12 (w : Int) (h0 : 0 ≤ w) (h1 : w ≤ 12) : w + s2 w.toNat ≤ 14 := by
  have := step_le_G (show w.toNat ≤ 12 by omega)
  rw [G_val 12 14 (by decide +kernel)] at this
  unfold step at this; omega

/-! ## Cost `13 − s(n)` (the clocks `t = 3K − n`, `t = 2K − n`) -/

theorem stepA_in (T n : Nat) (y : Int) (hc : s2 (T - n - 1) + s2 n = 13) (h0 : 0 ≤ y) (h1 : y < 4096) :
    4095 - signedStep 4096 0 (T - n) y = diagStep n (4095 - y) := by
  rw [ss_nonneg _ _ h0]
  have := s2_c12 y h0 h1
  unfold diagStep
  omega

theorem stepA_neg (T n : Nat) (y : Int) (hc : s2 (T - n - 1) + s2 n = 13) (h0 : y < 0) (h1 : -2048 ≤ y) :
    4095 - signedStep 4096 0 (T - n) y = (-1 - y) + s2 (-1 - y).toNat + 13 - s2 n ∧
      0 ≤ signedStep 4096 0 (T - n) y := by
  rw [ss_neg _ _ h0]
  have := s2_lt11 (-1 - y) (by omega) (by omega)
  omega

theorem stepA_hi (T n : Nat) (y : Int) (hc : s2 (T - n - 1) + s2 n = 13) (h0 : 4096 ≤ y) (h1 : y < 8192) :
    signedStep 4096 0 (T - n) y - 4096 = (y - 4096) + s2 (y - 4096).toNat - 12 + s2 n := by
  rw [ss_nonneg _ _ (by omega), s2_hi12 y h0 h1]
  omega

theorem stepA_lo (T n : Nat) (y : Int) (hc : s2 (T - n - 1) + s2 n = 13) (h1 : -2048 ≤ y) :
    -13 + (s2 n : Int) ≤ signedStep 4096 0 (T - n) y := by
  by_cases h0 : 0 ≤ y
  · rw [ss_nonneg _ _ h0]; omega
  · have := (stepA_neg T n y hc (by omega) h1).2; omega

/-! ## Comparison with the forward process -/

theorem diag_le_fstep (n H X : Nat) (x : Int) (h0 : 0 ≤ x) (hx : x ≤ X) :
    diagStep n x ≤ fstep 1 H n X := by
  have := step_le_G (show x.toNat ≤ X by omega)
  unfold step at this
  have hf : (G X : Int) + 1 - s2 n ≤ (fstep 1 H n X : Int) := by
    unfold fstep; omega
  unfold diagStep; omega

theorem diagRun_succ (a j : Nat) (v : Int) : diagRun a (j + 1) v = diagStep (a + j) (diagRun a j v) := by
  rw [diagRun_add a j 1 v]; rfl

theorem diag_le_fwd (a H X : Nat) (v : Int) (hv : v ≤ X) :
    ∀ j, (∀ i, i < j → 0 ≤ diagRun a i v) → diagRun a j v ≤ fwdRun 1 H a j X := by
  intro j
  induction j with
  | zero => intro _; exact hv
  | succ j ih =>
    intro hin
    rw [diagRun_succ, fwdRun_succ]
    exact diag_le_fstep _ _ _ _ (hin j (by omega)) (ih (fun i hi => hin i (by omega)))

theorem diag_growth (a : Nat) (v : Int) :
    ∀ j, (∀ i, i < j → 0 ≤ diagRun a i v ∧ diagRun a i v < 4096) → diagRun a j v ≤ v + 13 * j := by
  intro j
  induction j with
  | zero => intro _; simp [diagRun]
  | succ j ih =>
    intro hin
    have h1 := ih (fun i hi => hin i (by omega))
    have h2 := hin j (by omega)
    have := s2_le_of_lt_pow 12 (diagRun a j v).toNat (by rw [pow12]; omega)
    rw [diagRun_succ]; unfold diagStep; omega

/-- A linear check of a forward run: every value up to `k` steps is `≤ M`. -/
def fwdLin (c : Int) (H M : Nat) : Nat → Nat → Nat → Bool
  | _, 0, x => decide (x ≤ M)
  | i0, k + 1, x => decide (x ≤ M) && fwdLin c H M (i0 + 1) k (fstepc c H i0 x)

theorem fstepc_eq (c : Int) (H i x : Nat) : fstepc c H i x = fstep c H i x := by
  unfold fstepc fstep; rw [Gc_eq, s2c_eq]

theorem fwdLin_sound (c : Int) (H M : Nat) :
    ∀ k i0 x, fwdLin c H M i0 k x = true → ∀ j, j ≤ k → fwdRun c H i0 j x ≤ M := by
  intro k
  induction k with
  | zero =>
    intro i0 x h j hj
    rw [show j = 0 by omega]; simpa [fwdLin, fwdRun] using h
  | succ k ih =>
    intro i0 x h j hj
    simp only [fwdLin, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases j with _ | j
    · exact h.1
    · show fwdRun c H (i0 + 1) j (fstep c H i0 x) ≤ M
      rw [← fstepc_eq]; exact ih _ _ h.2 j (by omega)

/-! ## The envelope after a late re-entry (round 3 §5) -/

/-- Floor 30 from clock 264 to 512, then `Z₃₆` from clock 512. -/
def Env (n : Nat) : Nat :=
  if n ≤ 512 then fwdRun 1 30 264 (n - 264) 30 else fwdRun 1 36 512 (n - 512) 36

theorem env_lin : fwdLin 1 30 68 264 248 30 = true := by decide +kernel

theorem env_512 : fwdRun 1 30 264 248 30 ≤ 36 := by
  rw [← fwdRunc_eq]; decide +kernel

theorem env_lo (n : Nat) : 30 ≤ Env n := by
  unfold Env
  split
  · exact fwdRun_ge 1 30 _ _ _ (Nat.le_refl _)
  · exact Nat.le_trans (by decide) (fwdRun_ge 1 36 _ _ _ (Nat.le_refl _))

theorem env_hi (n : Nat) (h : 264 ≤ n) : Env n ≤ 68 := by
  unfold Env
  split
  · exact fwdLin_sound 1 30 68 248 264 30 env_lin (n - 264) (by omega)
  · have := late_start 36 68 9 fwd36 (n - 512) 9 0 (Nat.le_refl _) (by decide)
    rwa [show (2 : Nat) ^ 9 + 0 = 512 from rfl] at this

theorem env_step (n : Nat) (h : 264 ≤ n) (x : Int) (h0 : 0 ≤ x) (hx : x ≤ Env n) :
    diagStep n x ≤ Env (n + 1) := by
  unfold Env at hx ⊢
  by_cases h1 : n + 1 ≤ 512
  · rw [if_pos (by omega)] at hx
    rw [if_pos h1, show n + 1 - 264 = (n - 264) + 1 by omega, fwdRun_succ,
      show 264 + (n - 264) = n by omega]
    exact diag_le_fstep _ _ _ _ h0 hx
  · rw [if_neg h1]
    by_cases h2 : n ≤ 512
    · rw [if_pos h2] at hx
      have hn : n = 512 := by omega
      subst hn
      rw [show (512 : Nat) - 264 = 248 from rfl] at hx
      have hx' : x ≤ ((36 : Nat) : Int) := by have := env_512; omega
      exact diag_le_fstep _ _ _ _ h0 hx'
    · rw [if_neg h2] at hx
      rw [show n + 1 - 512 = (n - 512) + 1 by omega, fwdRun_succ, show 512 + (n - 512) = n by omega]
      exact diag_le_fstep _ _ _ _ h0 hx

theorem fwd36_block (b : Nat) (hb : 9 ≤ b) : fwdRun 1 36 (2 ^ b) (2 ^ b) 36 = 36 := by
  have h1 := fwdRun_shift 1 36 b (2 ^ b) 0 36 (by omega)
  rw [Nat.add_zero] at h1
  rw [h1]
  exact (fwd36.up b hb).2

theorem env_4096 : Env 4096 = 36 := by
  unfold Env
  rw [if_neg (by decide)]
  have b9 := fwd36_block 9 (by decide)
  have b10 := fwd36_block 10 (by decide)
  have b11 := fwd36_block 11 (by decide)
  rw [show (2 : Nat) ^ 9 = 512 from rfl] at b9
  rw [show (2 : Nat) ^ 10 = 1024 from rfl] at b10
  rw [show (2 : Nat) ^ 11 = 2048 from rfl] at b11
  rw [show 4096 - 512 = 512 + (1024 + 2048) from rfl, fwdRun_add, b9, fwdRun_add, b10, b11]

/-! ## The two intervals with cost `13 − s(n)` -/

section IntA

variable (Y : Nat → Int) (T : Nat)

/-- The standing hypotheses on one interval. -/
structure IntA : Prop where
  hc : ∀ n, n < 4096 → s2 (T - n - 1) + s2 n = 13
  hst : ∀ n, n < 4096 → Y (n + 1) = signedStep 4096 0 (T - n) (Y n)
  hlo : ∀ n, n ≤ 4096 → -2048 ≤ Y n
  hhi : ∀ n, n ≤ 4096 → Y n ≤ 4120

variable {Y T}

theorem IntA.lo13 (hA : IntA Y T) (m : Nat) (hm : m < 4096) : -13 + (s2 m : Int) ≤ Y (m + 1) := by
  rw [hA.hst m hm]; exact stepA_lo T m _ (hA.hc m hm) (hA.hlo m (by omega))

/-- A negative state after clock 0 comes back with `V ≤ 27`. -/
theorem IntA.reentry (hA : IntA Y T) (n : Nat) (h1 : 1 ≤ n) (h2 : n < 4096) (hneg : Y n < 0) :
    4095 - Y (n + 1) ≤ 27 := by
  have hl := hA.lo13 (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hl
  have hr := stepA_neg T n (Y n) (hA.hc n h2) hneg (by omega)
  have hF := F_le12 (-1 - Y n) (by omega) (by omega)
  rw [hA.hst n h2]; omega

theorem IntA.diag_follow (hA : IntA Y T) (a : Nat) :
    ∀ j, a + j ≤ 4096 → (∀ i, i < j → 0 ≤ diagRun a i (4095 - Y a) ∧ diagRun a i (4095 - Y a) < 4096) →
      4095 - Y (a + j) = diagRun a j (4095 - Y a) := by
  intro j
  induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro hj hin
    have e := ih (by omega) (fun i hi => hin i (by omega))
    have hi := hin j (by omega)
    rw [diagRun_succ, ← e, show a + (j + 1) = a + j + 1 by omega, hA.hst (a + j) (by omega)]
    exact stepA_in T (a + j) _ (hA.hc _ (by omega)) (by omega) (by omega)

theorem IntA.diag_follow' (hA : IntA Y T) (a : Nat) :
    ∀ j, a + j ≤ 4096 → (∀ i, i < j → 0 ≤ Y (a + i) ∧ Y (a + i) < 4096) →
      4095 - Y (a + j) = diagRun a j (4095 - Y a) := by
  intro j
  induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro hj hin
    have e := ih (by omega) (fun i hi => hin i (by omega))
    have hi := hin j (by omega)
    rw [diagRun_succ, ← e, show a + (j + 1) = a + j + 1 by omega, hA.hst (a + j) (by omega)]
    exact stepA_in T (a + j) _ (hA.hc _ (by omega)) hi.1 hi.2

/-- **The late re-entry.** -/
theorem IntA.late (hA : IntA Y T) (i0 : Nat) (hi0 : 264 ≤ i0) (hi1 : i0 ≤ 4096)
    (hv : 4095 - Y i0 ≤ 30) : ∀ n, i0 ≤ n → n ≤ 4096 → 4095 - Y n ≤ Env n := by
  intro n hn1
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn2
    by_cases he : i0 = n + 1
    · subst he; have := env_lo (n + 1); omega
    have hle := ih (by omega) (by omega)
    have hE := env_hi n (by omega)
    have hhi := hA.hhi n (by omega)
    rw [hA.hst n (by omega)]
    by_cases hin : Y n < 4096
    · rw [stepA_in T n _ (hA.hc n (by omega)) (by omega) hin]
      exact env_step n (by omega) _ (by omega) hle
    · have h := stepA_hi T n (Y n) (hA.hc n (by omega)) (by omega) (by omega)
      have := env_lo (n + 1)
      omega

/-- `y ≥ −1` at the end of the interval. -/
theorem IntA.end_ge (hA : IntA Y T) : -1 ≤ Y 4096 := by
  have := hA.lo13 4095 (by decide)
  rw [s2_val 4095 12 (by decide +kernel), show 4095 + 1 = 4096 from rfl] at this
  omega

/-- Without a small value on `[lo, K]` the state is `≥ 0` there (before `K`). -/
theorem IntA.nonneg_of (hA : IntA Y T) (lo : Nat) (hlo : 1 ≤ lo)
    (h : ∀ n, lo ≤ n → n ≤ 4096 → 30 < 4095 - Y n) : ∀ n, lo ≤ n → n < 4096 → 0 ≤ Y n := by
  intro n h1 h2
  refine Classical.byContradiction fun hneg => ?_
  have := hA.reentry n (by omega) h2 (by omega)
  have := h (n + 1) (by omega) (by omega)
  omega

/-- **First interval.** At its end `y = −1` or `V ≤ 2061`. -/
theorem IntA.first (hA : IntA Y T) : Y 4096 = -1 ∨ 4095 - Y 4096 ≤ 2061 := by
  by_cases h : ∃ n, 2048 ≤ n ∧ n ≤ 4096 ∧ 4095 - Y n ≤ 30
  · obtain ⟨n, h1, h2, h3⟩ := h
    have := hA.late n (by omega) h2 h3 4096 h2 (Nat.le_refl _)
    rw [env_4096] at this; omega
  have h' : ∀ n, 2048 ≤ n → n ≤ 4096 → 30 < 4095 - Y n := by
    intro n h1 h2; exact Classical.byContradiction fun h3 => h ⟨n, h1, h2, by omega⟩
  have hnn := hA.nonneg_of 2048 (by decide) h'
  have hend := hA.end_ge
  by_cases hY : Y 4096 < 0
  · left; omega
  right
  have hact : ∀ i, i ≤ 2048 → 0 ≤ Y (2048 + i) ∧ 30 < 4095 - Y (2048 + i) := by
    intro i hi
    refine ⟨?_, h' (2048 + i) (by omega) (by omega)⟩
    rcases Nat.lt_or_ge (2048 + i) 4096 with h5 | h5
    · exact hnn _ (by omega) h5
    · rw [show 2048 + i = 4096 by omega]; omega
  have hcap := cap_4096 (4095 - Y 2048) (fun j hj => by
    rw [← hA.diag_follow' 2048 j (by omega) (fun i hi => by
      have := hact i (by omega); omega)]
    have := hact j hj; omega)
  rw [← hA.diag_follow' 2048 2048 (by decide) (fun i hi => by
    have := hact i (by omega); omega)] at hcap
  exact hcap

/-- The exact step with cost `13 − s(n)`, for the kernel. -/
def ystepA (n : Nat) (y : Int) : Int :=
  if 0 ≤ y then y + (s2c y.toNat : Int) - (13 - (s2c n : Int))
  else y + 4096 - (s2c (-1 - y).toNat : Int) - (13 - (s2c n : Int))

def yrunA : Nat → Nat → Int → Int
  | _, 0, y => y
  | n, k + 1, y => yrunA (n + 1) k (ystepA n y)

theorem yrunA_succ : ∀ k n y, yrunA n (k + 1) y = ystepA (n + k) (yrunA n k y) := by
  intro k
  induction k with
  | zero => intro n y; rfl
  | succ k ih =>
    intro n y
    show yrunA (n + 1) (k + 1) (ystepA n y) = _
    rw [ih, show n + 1 + k = n + (k + 1) by omega]; rfl

/-- Starts above `K` at the second interval: `V ≤ 30` at clock 264, or a checkpoint
    `a ≤ V_a ≤ 13` at a clock `a ≤ 5`. -/
def okZ (z : Nat) : Bool :=
  decide (4095 - yrunA 0 264 (4096 + z) ≤ 30) ||
    (List.range 6).any (fun a => decide ((a : Int) ≤ 4095 - yrunA 0 a (4096 + z) ∧
      4095 - yrunA 0 a (4096 + z) ≤ 13))

theorem okZ_all : ∀ z, z < 25 → okZ z = true := by decide +kernel

theorem line_2061 : fwdLin 1 2061 4095 0 264 2061 = true := by decide +kernel

theorem IntA.ystep (hA : IntA Y T) (n : Nat) (hn : n < 4096) : Y (n + 1) = ystepA n (Y n) := by
  have hc := hA.hc n hn
  rw [hA.hst n hn]
  unfold ystepA; simp only [s2c_eq]
  by_cases h0 : 0 ≤ Y n
  · rw [if_pos h0, ss_nonneg _ _ h0]; omega
  · rw [if_neg h0, ss_neg _ _ (by omega)]; omega

theorem IntA.yrun (hA : IntA Y T) : ∀ n, n ≤ 4096 → Y n = yrunA 0 n (Y 0) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [hA.ystep n (by omega), ih (by omega), yrunA_succ, Nat.zero_add]

/-- **Second interval.** From `y = −1` or `V ≤ 2061`, at its end `y = −1` or `V ≤ 36`. -/
theorem IntA.second (hA : IntA Y T) (h0 : Y 0 = -1 ∨ 4095 - Y 0 ≤ 2061) :
    Y 4096 = -1 ∨ 4095 - Y 4096 ≤ 36 := by
  by_cases h : ∃ n, 264 ≤ n ∧ n ≤ 4096 ∧ 4095 - Y n ≤ 30
  · obtain ⟨n, h1, h2, h3⟩ := h
    have := hA.late n h1 h2 h3 4096 h2 (Nat.le_refl _)
    rw [env_4096] at this; right; omega
  have h' : ∀ n, 264 ≤ n → n ≤ 4096 → 30 < 4095 - Y n := by
    intro n h1 h2; exact Classical.byContradiction fun h3 => h ⟨n, h1, h2, by omega⟩
  have hnn := hA.nonneg_of 264 (by decide) h'
  have hend := hA.end_ge
  by_cases hY : Y 4096 < 0
  · left; omega
  exfalso
  have key : ∃ a : Nat, a ≤ 56 ∧ (a : Int) ≤ 4095 - Y a ∧ 4095 - Y a < 4096 ∧
      ∀ j, a + j ≤ 264 → (∀ i, i < j → 0 ≤ diagRun a i (4095 - Y a) ∧ diagRun a i (4095 - Y a) < 4096) →
        diagRun a j (4095 - Y a) < 4096 := by
    rcases h0 with hm1 | hv
    · have hr := stepA_neg T 0 (Y 0) (hA.hc 0 (by decide)) (by omega) (by omega)
      rw [show (-1 - Y 0).toNat = 0 by omega, s2_zero, ← hA.hst 0 (by decide)] at hr
      simp only [Nat.zero_add] at hr
      refine ⟨1, by decide, by omega, by omega, fun j hj hin => ?_⟩
      have := diag_growth 1 _ j hin; omega
    · have hl := hA.hlo 0 (by decide)
      have hh := hA.hhi 0 (by decide)
      by_cases hz : Y 0 < 4096
      · refine ⟨0, by decide, by simp; omega, by omega, fun j hj hin => ?_⟩
        have h1 := diag_le_fwd 0 2061 2061 (4095 - Y 0) (by omega) j (fun i hi => (hin i hi).1)
        have h2 := fwdLin_sound 1 2061 4095 264 0 2061 line_2061 j (by omega)
        omega
      · have hok := okZ_all (Y 0 - 4096).toNat (by omega)
        have hY0 : Y 0 = 4096 + ((Y 0 - 4096).toNat : Int) := by omega
        unfold okZ at hok
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hok
        rcases hok with h264 | ⟨a, ha, hva⟩
        · have := hA.yrun 264 (by decide)
          rw [hY0] at this
          have := h' 264 (Nat.le_refl _) (by decide)
          omega
        · have e := hA.yrun a (by omega)
          rw [hY0] at e
          rw [← e] at hva
          refine ⟨a, by omega, hva.1, by omega, fun j hj hin => ?_⟩
          have := diag_growth a _ j hin; omega
  obtain ⟨a, ha, hva, hvb, hgrow⟩ := key
  obtain ⟨c, hc1, hc2, hc3⟩ := return_diag 12 a (4095 - Y a) (by rw [pow12]; omega) hva
    (by rw [pow12]; omega) (Or.inl ha)
  rw [pow12] at hc1 hc2
  have hc3' : ∀ j, j < c → 0 ≤ diagRun a j (4095 - Y a) ∧ diagRun a j (4095 - Y a) < 4096 := by
    intro j hj; have := hc3 j hj; rw [pow12] at this; exact this
  have hgt : 264 < a + c := by
    refine Classical.byContradiction fun hle => ?_
    have := hgrow c (by omega) hc3'
    omega
  have e := hA.diag_follow a c hc1 hc3'
  rcases Nat.lt_or_ge (a + c) 4096 with h5 | h5
  · have := hnn (a + c) (by omega) h5; omega
  · rw [show a + c = 4096 by omega] at e; omega

end IntA

/-! ## The clocks `t = K − n` (cost `12 − s(n)`, round 3 §11) -/

section IntB

variable (Y : Nat → Int) (T : Nat)

structure IntB : Prop where
  hc : ∀ n, n < 4096 → s2 (T - n - 1) + s2 n = 12
  hst : ∀ n, n < 4096 → Y (n + 1) = signedStep 4096 0 (T - n) (Y n)
  hhi : ∀ n, n ≤ 1935 → Y n ≤ 4120

/-- The bounds `w ≤ W` (below `K`) and `z ≤ Z` (above `K`), with `y ≥ 0`. -/
def InvB (n W Z : Nat) : Prop :=
  0 ≤ Y n ∧ (Y n < 4096 → 4095 - Y n ≤ W) ∧ (4096 ≤ Y n → Y n - 4096 ≤ Z)

variable {Y T}

def nW (n W : Nat) : Nat := max (G W - s2 n) (10 - s2 n)
def nZ (n Z : Nat) : Nat := min 24 (max (G Z + s2 n - 11) (s2 n - 1))
def nWc (n W : Nat) : Nat := max (Gc W - s2c n) (10 - s2c n)
def nZc (n Z : Nat) : Nat := min 24 (max (Gc Z + s2c n - 11) (s2c n - 1))

theorem nWc_eq (n W : Nat) : nWc n W = nW n W := by unfold nWc nW; rw [Gc_eq, s2c_eq]
theorem nZc_eq (n Z : Nat) : nZc n Z = nZ n Z := by unfold nZc nZ; rw [Gc_eq, s2c_eq]

theorem InvB.mono {n W Z W' Z' : Nat} (h : InvB Y n W Z) (hW : W ≤ W') (hZ : Z ≤ Z') :
    InvB Y n W' Z' :=
  ⟨h.1, fun a => by have := h.2.1 a; omega, fun a => by have := h.2.2 a; omega⟩

theorem IntB.inv_step (hB : IntB Y T) (n : Nat) (hn : n < 1935) (W Z : Nat) (hW : W ≤ 100)
    (hI : InvB Y n W Z) : InvB Y (n + 1) (nW n W) (nZ n Z) := by
  obtain ⟨h0, hw, hz⟩ := hI
  have hc := hB.hc n (by omega)
  have h1 := hB.hhi (n + 1) (by omega)
  have h2 := hB.hhi n (by omega)
  unfold InvB nW nZ
  rw [hB.hst n (by omega)] at h1 ⊢
  rw [ss_nonneg _ _ h0] at h1 ⊢
  by_cases hin : Y n < 4096
  · have hwW := hw hin
    have hc12 := s2_c12 (Y n) h0 hin
    have hst := step_le_G (show (4095 - Y n).toNat ≤ W by omega)
    have hG := G_le_add W 7 (by rw [show (2 : Nat) ^ 7 = 128 from rfl]; omega)
    unfold step at hst
    refine ⟨by omega, fun _ => by omega, fun _ => by omega⟩
  · have hzZ := hz (by omega)
    have hs := s2_hi12 (Y n) (by omega) (by omega)
    have hst := step_le_G (show (Y n - 4096).toNat ≤ Z by omega)
    unfold step at hst
    refine ⟨by omega, fun _ => by omega, fun _ => by omega⟩

/-- Forces its argument to a numeral before continuing (keeps kernel terms small). -/
def frc {α : Type} (a : Nat) (f : Nat → α) : α :=
  match a with
  | 0 => f 0
  | a + 1 => f (a + 1)

theorem frc_eq {α : Type} (a : Nat) (f : Nat → α) : frc a f = f a := by cases a <;> rfl

def absGo : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, W, Z => (W, Z)
  | k + 1, n, W, Z => frc (nWc n W) fun w => frc (nZc n Z) fun z => absGo k (n + 1) w z

def absOk : Nat → Nat → Nat → Nat → Bool
  | 0, _, W, _ => decide (W ≤ 100)
  | k + 1, n, W, Z => decide (W ≤ 100) &&
      frc (nWc n W) fun w => frc (nZc n Z) fun z => absOk k (n + 1) w z

theorem absGo_succ (k n W Z : Nat) : absGo (k + 1) n W Z = absGo k (n + 1) (nWc n W) (nZc n Z) := by
  simp only [absGo, frc_eq]

theorem absOk_succ (k n W Z : Nat) :
    absOk (k + 1) n W Z = (decide (W ≤ 100) && absOk k (n + 1) (nWc n W) (nZc n Z)) := by
  simp only [absOk, frc_eq]

theorem IntB.abs_sound (hB : IntB Y T) : ∀ k n W Z, n + k ≤ 1935 → absOk k n W Z = true →
    InvB Y n W Z → (∀ j, j ≤ k → 0 ≤ Y (n + j)) ∧
      InvB Y (n + k) (absGo k n W Z).1 (absGo k n W Z).2 := by
  intro k
  induction k with
  | zero =>
    intro n W Z _ _ hI
    exact ⟨fun j hj => by rw [show j = 0 by omega]; exact hI.1, hI⟩
  | succ k ih =>
    intro n W Z hk hok hI
    rw [absOk_succ] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hI' := hB.inv_step n (by omega) W Z hok.1 hI
    rw [← nWc_eq, ← nZc_eq] at hI'
    obtain ⟨ha, hb⟩ := ih (n + 1) _ _ (by omega) hok.2 hI'
    refine ⟨fun j hj => ?_, by rw [show n + (k + 1) = n + 1 + k by omega, absGo_succ]; exact hb⟩
    rcases j with _ | j
    · exact hI.1
    · rw [show n + (j + 1) = n + 1 + j by omega]; exact ha j (by omega)

set_option maxRecDepth 100000 in
theorem abs_ok : absOk 1934 1 38 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem abs_end : (absGo 1929 1 38 16).1 ≤ 4 ∧ (absGo 1929 1 38 16).2 ≤ 5 := by decide +kernel

theorem absOk_prefix : ∀ k m n W Z, absOk (k + m) n W Z = true → absOk k n W Z = true := by
  intro k
  induction k with
  | zero =>
    intro m n W Z h
    rcases m with _ | m
    · exact h
    · rw [Nat.zero_add, absOk_succ] at h
      simp only [absOk, Bool.and_eq_true] at h ⊢; exact h.1
  | succ k ih =>
    intro m n W Z h
    rw [show k + 1 + m = (k + m) + 1 by omega, absOk_succ] at h
    rw [absOk_succ]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih m _ _ _ h.2⟩

theorem IntB.r3 (hB : IntB Y T) (m : Nat) (hm : m < 1935) (h0 : 0 ≤ Y m) :
    Y (m + 1) - 4096 = R3.step m (Y m - 4096) := by
  have hc := hB.hc m (by omega)
  have hh := hB.hhi m (by omega)
  rw [hB.hst m (by omega), ss_nonneg _ _ h0]
  unfold R3.step
  by_cases hin : Y m < 4096
  · rw [if_pos (by omega), show -1 - (Y m - 4096) = 4095 - Y m by omega]
    have := s2_c12 (Y m) h0 hin; omega
  · rw [if_neg (by omega), s2_hi12 (Y m) (by omega) (by omega)]; omega

/-- **Round 3 §11.** From `y = −1` or `V ≤ 36` at `t = K`, the state is 4097 at `t = 2161`. -/
theorem IntB.final (hB : IntB Y T) (h0 : Y 0 = -1 ∨ 4095 - Y 0 ≤ 36) : Y 1935 = 4097 := by
  have hI1 : InvB Y 1 38 16 := by
    rcases h0 with hm1 | hv
    · have hc := hB.hc 0 (by decide)
      have e := hB.hst 0 (by decide)
      rw [ss_neg _ _ (by omega), hm1, show (-1 - (-1 : Int)).toNat = 0 from rfl, s2_zero] at e
      simp only [Nat.zero_add, s2_zero] at e hc
      unfold InvB; omega
    · have hh := hB.hhi 0 (by decide)
      have hI0 : InvB Y 0 36 24 := ⟨by omega, fun _ => by omega, fun _ => by omega⟩
      have := hB.inv_step 0 (by decide) 36 24 (by decide) hI0
      rw [← nWc_eq, ← nZc_eq] at this
      exact this.mono (by decide +kernel) (by decide +kernel)
  have ⟨hpos, _⟩ := hB.abs_sound 1934 1 38 16 (by decide) abs_ok hI1
  have ⟨_, hI⟩ := hB.abs_sound 1929 1 38 16 (by decide) (absOk_prefix 1929 5 1 38 16 abs_ok) hI1
  obtain ⟨hW, hZ⟩ := abs_end
  obtain ⟨_, hw, hz⟩ := hI
  rw [show 1 + 1929 = 1930 from rfl] at hw hz
  have lo : -5 ≤ Y 1930 - 4096 := by
    by_cases h : Y 1930 < 4096
    · have := hw h; omega
    · omega
  have hi : Y 1930 - 4096 ≤ 5 := by
    by_cases h : 4096 ≤ Y 1930
    · have := hz h; omega
    · omega
  have e0 := hB.r3 1930 (by decide) (hpos 1929 (by decide))
  have e1 := hB.r3 1931 (by decide) (hpos 1930 (by decide))
  have e2 := hB.r3 1932 (by decide) (hpos 1931 (by decide))
  have e3 := hB.r3 1933 (by decide) (hpos 1932 (by decide))
  have e4 := hB.r3 1934 (by decide) (hpos 1933 (by decide))
  have h5 := R3.at1930 _ lo hi
  unfold R3.five at h5
  rw [← e0, ← e1, ← e2, ← e3, ← e4] at h5
  simp only [Nat.reduceAdd] at h5
  omega

end IntB

end Cand
end DR
