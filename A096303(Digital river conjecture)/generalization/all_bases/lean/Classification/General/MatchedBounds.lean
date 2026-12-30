import Classification.General.ShiftedPortion

/-! The two comparisons for a single matched cell of width b^(r+1).
The smaller time cells have width b^r. Each argument stops before its
first possible violation of spatial digit separation. -/
namespace Classification.General.Matched

open Projection

/-- An exact first hit at coefficient A, from any polynomially bounded
entry in this group, cannot precede the subcritical part of the clock. -/
def Early (b r : Nat) (A d : Int) (allow : Int → Prop) : Prop :=
  ∀ {lo hi : Nat} {x : Nat → Nat} {τ w : Nat} {p : Int},
    PortionHit b A (b^(r+1)) lo hi x τ w → x lo ≤ square (r+2) →
    allow p → PortionPhase b A lo hi x p → (A+2-d).toNat*b^r < hi

/-- A uniform linear peak for exact portions below the coefficient d.
No estimate on a larger class of inexact trajectories is assumed. -/
def LinearPeak (b : Nat) (d : Int) (K : Nat) (allow : Int → Prop) : Prop :=
  ∀ {a p : Int} {lo hi : Nat} {x : Nat → Nat}, a ≤ d-1 → lo ≤ hi →
    ExactPortion b a lo hi x → allow p → PortionPhase b a lo hi x p →
      x hi ≤ K*(x lo+1)

def jump (b r : Nat) (A : Int) := (b-1)*(r+2)+A.toNat+1

def budget (b r K : Nat) (A : Int) (a : Nat) := (2*K+1)^a * jump b r A

variable {b r K i a L T Y M B lo hi t τ w : Nat}
    {A d p : Int} {allow : Int → Prop} {x : Nat → Nat}

theorem budget_mono {i j : Nat} (h : i ≤ j) : budget b r K A i ≤ budget b r K A j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)

theorem budget_ge (b r K : Nat) (A : Int) (a : Nat) :
    jump b r A ≤ budget b r K A a :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))

theorem budget_step (b r K : Nat) (A : Int) (a : Nat) :
    K*(budget b r K A a+1) ≤ budget b r K A (a+1) := by
  have hp : 1 ≤ budget b r K A a :=
    Nat.le_trans (by unfold jump; omega : 1 ≤ jump b r A) (budget_ge _ _ _ _ _)
  have le := Nat.le_mul_of_pos_right K hp
  rw [show budget b r K A (a+1) = (2*K+1)*budget b r K A a by
    unfold budget; rw [Nat.pow_succ, Nat.mul_comm ((2*K+1)^a), Nat.mul_assoc]]
  rw [Nat.succ_mul, Nat.mul_assoc, Nat.mul_succ]
  omega

/-- All size conditions independent of the particular portion. -/
structure Control (b r K : Nat) (A d : Int) (allow : Int → Prop) : Prop where
  base : 2 ≤ b
  small : square (r+2) < b^r
  reserve : budget b r K A b ≤ square (r+1)
  rotates : Rotates (b^r) allow
  early : Early b r A d allow
  peak : LinearPeak b d K allow

theorem Control.budget_le (cfg : Control b r K A d allow) (ha : a ≤ b) :
    budget b r K A a ≤ square (r+1) := Nat.le_trans (budget_mono ha) cfg.reserve

theorem Control.jump_le (cfg : Control b r K A d allow) :
    (b-1)*(r+2)+A.toNat ≤ square (r+2) := by
  have le := Nat.le_trans (budget_ge _ _ _ _ _) cfg.reserve
  have sq : square (r+1) ≤ square (r+2) :=
    Nat.mul_le_mul (by omega : r+1 ≤ r+2) (by omega)
  unfold jump at le
  omega

theorem Control.fit (cfg : Control b r K A d allow) : square (r+2) < b^(r+1) :=
  Nat.lt_trans cfg.small (Nat.pow_lt_pow_succ cfg.base)

theorem Control.room (cfg : Control b r K A d allow) : square (r+1) < b^(r+1) :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : r+1 ≤ r+2) (by omega)) cfg.fit

/-- Before the cutoff, a first crossing of the next pivot would be a
forbidden hit by the translated nonnegative portion. -/
theorem Control.early_cell (cfg : Control b r K A d allow)
    (hit : PortionHit b A (b^(r+2)) lo hi x τ w) (ok : allow p) (hp : PortionPhase b A lo hi x p)
    (hL : L = i*b^(r+1)) (init : x (max lo L) ≤ L + square (r+2))
    (hl : max lo L ≤ t) (ht : t ≤ hi) (cell : t ≤ L+b^(r+1))
    (early : t ≤ L+(A+2-d).toNat*b^r) :
    x t < L+b^(r+1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases good : x t < L+b^(r+1)
    · exact good
    obtain ⟨s, hs, hs', start, above⟩ := hit.excess_start cfg.base (Nat.le_max_left _ _)
      hl ht init cfg.jump_le (by omega)
    have lower : L ≤ s := by omega
    have strict : s < t := by
      by_cases e : s = t
      · rw [e] at start
        have := cfg.fit
        omega
      omega
    have prior (j : Nat) (hj : s ≤ j) (hj' : j < t) : x j < L+b^(r+1) :=
      ih j hj' (by omega) (by omega) (by omega) (by omega)
    have exactLow := (hit.portion.restrict (by omega : lo ≤ s) ht).matched cfg.base
      hL lower cell above prior
    have atClock : t-L ≤ b^(r+1) := by omega
    have low : PortionHit b A (b^(r+1)) (s-L) (t-L) (cut L x)
        (b^(r+1)-(t-L)) (x t-(L+b^(r+1))) := by
      refine ⟨by omega, exactLow, ?_, Nat.add_sub_of_le atClock, ?_⟩
      · intro u hu hu'
        have := prior (L+u) (by omega) (by omega)
        unfold cut
        omega
      rw [cut, Nat.add_sub_of_le (by omega : L ≤ t)]
      omega
    have first : cut L x (s-L) ≤ square (r+2) := by
      rw [cut, Nat.add_sub_of_le lower]
      omega
    have phase := (hp.restrict (by omega : lo ≤ s) ht).matched lower (by omega) above
    have hd : b^r ∣ L := by
      rw [hL]
      exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow b (Nat.le_succ _)) _
    have := cfg.early low first (cfg.rotates L hd p ok) phase
    omega

/-- A complete or truncated later R-cell propagates a bounded entry.
An earlier small state may cross Y afresh any number of times. -/
theorem Control.late_cell (cfg : Control b r K A d allow)
    (hit : PortionHit b A (b^(r+2)) lo hi x τ w) (ok : allow p) (hp : PortionPhase b A lo hi x p)
    (time : b^r ∣ T) (space : b^(r+1) ∣ Y) (cost : coefficient b A T Y ≤ d-1)
    (init : x (max lo T) ≤ Y+M) (gain : (b-1)*(r+2)+A.toNat ≤ M)
    (next : K*(M+1) ≤ B) (fit : B < b^(r+1))
    (hl : max lo T ≤ t) (ht : t ≤ hi) (cell : t ≤ T+b^r) :
    x t ≤ Y+B := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases below : x t < Y
    · omega
    obtain ⟨s, hs, hs', start, above⟩ := hit.excess_start cfg.base (Nat.le_max_left _ _)
      hl ht init gain (by omega)
    have low : T ≤ s := by omega
    have prior (j : Nat) (hj : s ≤ j) (hj' : j < t) : x j < Y+b^(r+1) := by
      have := ih j hj' (by omega) (by omega) (by omega)
      omega
    have exactLow := (hit.portion.restrict (by omega : lo ≤ s) ht).shift_prefixes cfg.base
      time space low cell above prior
    have norm := normal_drop cfg.base low (above s (Nat.le_refl _) hs')
      (hp s (by omega) (by omega))
    have bound := cfg.peak cost (by omega : s-T ≤ t-T) exactLow
      (cfg.rotates T time _ ok) (exactLow.phase cfg.base norm)
    rw [drop_eval _ _ (by omega : T ≤ t), drop_eval _ _ low] at bound
    have := Nat.mul_le_mul_left K (by omega : x s-Y+1 ≤ M+1)
    omega

end Classification.General.Matched
