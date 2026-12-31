import Classification.General.Projection

/-! Exact removal of independent clock and state prefixes in the
matched-cell induction of WeightedBridge §2. Bounds on the state are
needed only at inputs, so a crossing output is allowed. -/
namespace Classification.General

namespace Matched

def drop (T Y : Nat) (x : Nat → Nat) (t : Nat) := x (T+t)-Y

def coefficient (b : Nat) (A : Int) (T Y : Nat) : Int :=
  A + digits b Y - digits b T

def Rotates (R : Nat) (allow : Int → Prop) : Prop :=
  ∀ T : Nat, R ∣ T → ∀ p : Int, allow p → allow ((2 : Int)^T*p)

variable {b T Y R U t : Nat} {A p : Int} {x : Nat → Nat}

theorem drop_eval (x : Nat → Nat) (Y : Nat) (ht : T ≤ t) : drop T Y x (t-T) = x t-Y := by
  rw [drop, Nat.add_sub_of_le ht]

theorem digits_remove (hb : 2 ≤ b) {k : Nat} (hT : b^k ∣ T) (lo : T ≤ t)
    (hi : t < T+b^k) : digits b t = digits b T + digits b (t-T) := by
  obtain ⟨d, hd⟩ := hT
  rw [Nat.mul_comm] at hd
  have sum := digits_shift hb d k
  have sep := digits_prefix hb d k (t-T) (by omega)
  rw [← hd, Nat.add_sub_of_le lo] at sep
  rw [← hd] at sum
  rwa [sum]

private theorem digit_mod (hb : 2 ≤ b) (x : Nat) :
    ((b-1 : Nat) : Int) ∣ (digits b x : Int)-x := by
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.ofNat_emod, ← Int.ofNat_emod, digits_mod hb]

theorem normal_drop (hb : 2 ≤ b) (ht : T ≤ t) (hy : Y ≤ x t)
    (phase : Chart.Normal b A ⟨t, ↑(x t)⟩ p) :
    Chart.Normal b (coefficient b A T Y) ⟨t-T, ↑(drop T Y x (t-T))⟩ ((2 : Int)^T*p) := by
  have he : Chart.phase (coefficient b A T Y) ⟨t-T, ↑(drop T Y x (t-T))⟩ % ↑(b-1) =
      Chart.phase A ⟨t, ↑(x t)⟩ % ↑(b-1) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    rw [show Chart.phase (coefficient b A T Y) ⟨t-T, ↑(drop T Y x (t-T))⟩ -
          Chart.phase A ⟨t, ↑(x t)⟩ =
          ((digits b Y : Int)-Y) - ((digits b T : Int)-T) by
            rw [drop_eval _ _ ht]; simp only [Chart.phase, coefficient]; omega]
    exact Int.dvd_sub (digit_mod hb Y) (digit_mod hb T)
  have pow := congrArg (fun n : Nat => (n : Int)) (show (2 : Nat)^t = 2^(t-T)*2^T by
    rw [← Nat.pow_add, Nat.sub_add_cancel ht])
  dsimp only at pow
  rw [Int.ofNat_mul, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow, Int.ofNat_two] at pow
  unfold Chart.Normal at phase ⊢
  rw [he, phase]
  dsimp only
  rw [pow, Int.mul_assoc]

end Matched

open Matched Projection

variable {b t T Y lo hi h m n τ w s E : Nat} {A : Int} {x : Nat → Nat}

/-- The two prefixes may have different widths, in particular R for
time and Q for the spatial pivot. -/
theorem ExactPortion.shift_prefixes (seg : ExactPortion b A lo hi x) (hb : 2 ≤ b)
    (ht : b^m ∣ T) (hy : b^n ∣ Y) (start : T ≤ lo) (stop : hi ≤ T+b^m)
    (above : ∀ t, lo ≤ t → t ≤ hi → Y ≤ x t)
    (below : ∀ t, lo ≤ t → t < hi → x t < Y+b^n) :
    ExactPortion b (coefficient b A T Y) (lo-T) (hi-T) (drop T Y x) := by
  intro r hl hr
  have low : lo ≤ T+r := by omega
  have high : T+r < hi := by omega
  have h0 := above _ low (Nat.le_of_lt high)
  have h1 := above (T+r+1) (by omega) high
  have space := digits_remove hb hy h0 (below _ low high)
  have clock := digits_remove hb ht (by omega : T ≤ T+r) (by omega)
  rw [Nat.add_sub_cancel_left] at clock
  have eq := seg _ low high
  rw [Chart.positive, space, clock] at eq
  rw [Chart.positive, coefficient, drop, drop, show T+(r+1) = T+r+1 by omega]
  omega

/-- A portion whose inputs are below a level. Its last output can
be below the level too. This lets the same cell analysis treat hits
and misses. -/
structure BeforeTop (b : Nat) (A : Int) (P lo hi : Nat) (x : Nat → Nat) : Prop where
  portion : ExactPortion b A lo hi x
  below : ∀ t, lo ≤ t → t < hi → x t < P

theorem PortionHit.beforeTop {P : Nat} (hit : PortionHit b A P lo hi x τ w) :
    BeforeTop b A P lo hi x := ⟨hit.portion,hit.below⟩

/-- Restrict a portion to the final nonnegative excess above an arbitrary
pivot Y. A crossing from below costs at most one digit increment. -/
theorem BeforeTop.excess_start (hit : BeforeTop b A (b^h) lo hi x)
    (hb : 2 ≤ b) (hl : lo ≤ s) (hs : s ≤ t) (ht : t ≤ hi)
    (init : x s ≤ Y+E) (jump : (b-1)*h+A.toNat ≤ E) (endpt : Y ≤ x t) :
    ∃ u, s ≤ u ∧ u ≤ t ∧ x u ≤ Y+E ∧ ∀ j, u ≤ j → j ≤ t → Y ≤ x j := by
  induction t with
  | zero =>
    refine ⟨s, Nat.le_refl _, hs, init, ?_⟩
    intro j _ hj
    rwa [show j = 0 by omega]
  | succ t ih =>
    by_cases same : s = t+1
    · refine ⟨s, Nat.le_refl _, hs, init, ?_⟩
      intro j hj hj'
      rwa [show j = t+1 by omega]
    by_cases prev : x t < Y
    · have low : lo ≤ t := by omega
      have high : t < hi := ht
      have := hit.portion.growth hb low high (hit.below _ low high)
      refine ⟨t+1, hs, Nat.le_refl _, by omega, ?_⟩
      intro j hj hj'
      rwa [show j = t+1 by omega]
    obtain ⟨u, hu, hu', small, above⟩ := ih (by omega) (by omega) (by omega)
    refine ⟨u, hu, by omega, small, ?_⟩
    intro j hj hj'
    by_cases e : j = t+1
    · rwa [e]
    exact above j hj (by omega)

/-- Restrict a hit to the final nonnegative excess above an arbitrary
pivot Y. A crossing from below costs at most one digit increment. -/
theorem PortionHit.excess_start (hit : PortionHit b A (b^h) lo hi x τ w)
    (hb : 2 ≤ b) (hl : lo ≤ s) (hs : s ≤ t) (ht : t ≤ hi)
    (init : x s ≤ Y+E) (jump : (b-1)*h+A.toNat ≤ E) (endpt : Y ≤ x t) :
    ∃ u, s ≤ u ∧ u ≤ t ∧ x u ≤ Y+E ∧ ∀ j, u ≤ j → j ≤ t → Y ≤ x j :=
  hit.beforeTop.excess_start hb hl hs ht init jump endpt

end Classification.General
