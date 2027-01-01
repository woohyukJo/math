import Classification.General.WideRecoverLaw
import Classification.General.RecoverSize

/-!
Bounds for the digit chart in the wide-base comparison. The additional
20b clocks fit in the same radius estimate as the shorter small-base
delays. The estimate is symmetric in the two time allowances. -/
namespace Classification.General.WideRecover

open Recover

variable {b k Y t j : Nat} {A : Int} {x : Nat → Int}

/-- The room for 20b clocks comes from the unused allowance of b³ in
`Recover.space`, with all b³ replaced here by 20b. -/
theorem wide_space (hb : 128 ≤ b) (hk : b+4 ≤ k) :
    (b*k+20*b+1)*radius b k < b^k := by
  have len : 20*b ≤ b^3 := by
    have := Nat.mul_le_mul hb hb
    rw [Nat.pow_succ b 2,Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  simpa only [window,Nat.add_zero] using
    space (by omega : 11 ≤ b) len (Nat.zero_le _) (by omega : 6 ≤ k)

/-- The reverse bound starts at K = b². Every possible carry order
in this argument lies in that range. -/
theorem wide_height (hb : 128 ≤ b) (hk : b+4 ≤ k) :
    b^2 ≤ (b-1)*k := by
  have lower := Nat.mul_le_mul_left (b-1) hk
  rw [Nat.mul_add,Nat.sub_mul,Nat.one_mul] at lower
  rw [Nat.pow_two]
  omega

/-- The first loss occurs on input t, with crossing level Y. The rule
is only assumed at nonnegative inputs, even after the pivot clock. -/
structure Trial (b k Y t : Nat) (A : Int) (x : Nat → Int) : Prop where
  pivot : Pivot b k Y
  base : 128 ≤ b
  order : b+4 ≤ k
  lower : -(↑(b/4 : Nat):Int) ≤ A
  upper : A ≤ b
  before : t < Y
  late : Y ≤ t+(b-1)*k
  above : (Y:Int) ≤ x t
  inside : x t < (Y:Int)+↑(b^k : Nat)
  fall : x (t+1) < (Y:Int)
  rule : ∀ j, t ≤ j → j < Y+20*b → 0 ≤ x j →
    x (j+1) = Chart.positive b A j (x j).toNat

namespace Trial

variable (h : Trial b k Y t A x)
include h

theorem span (l : t ≤ j) (u : j ≤ Y+20*b) : (j-t+1)*radius b k < b^k := by
  have := h.late
  have := Nat.mul_le_mul_right k (Nat.sub_le b 1)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : j-t+1 ≤ b*k+20*b+1))
    (wide_space h.base h.order)

theorem clock (l : t ≤ j) (u : j ≤ Y+20*b) : Y ≤ j+b^k ∧ j < Y+b^k := by
  have lower := h.late
  have size := wide_space h.base h.order
  have large : 0 < radius b k := Nat.mul_pos (Nat.mul_pos (by decide)
    (by have := h.base; omega)) (by have := h.order; omega)
  have := Nat.le_mul_of_pos_right (b*k+20*b+1) large
  have := Nat.mul_le_mul_right k (Nat.sub_le b 1)
  omega

theorem move (l : t ≤ j) (u : j < Y+20*b)
    (low : (Y:Int) ≤ x j + ↑(b^k : Nat)) (high : x j < (Y:Int) + ↑(b^k : Nat)) :
    x j ≤ x (j+1)+↑(radius b k) ∧ x (j+1) ≤ x j+↑(radius b k) := by
  have size := h.pivot.wide
  have live : 0 ≤ x j := by omega
  have state := h.pivot.span (t:=(x j).toNat) (by omega) (by omega)
  have time := h.clock l (Nat.le_of_lt u)
  have cost := h.pivot.span time.1 time.2
  have eq := h.rule _ l u live
  have large := Nat.le_mul_of_pos_right b (by have := h.order; omega : 0 < k)
  have enough := Nat.mul_le_mul_right k (Nat.sub_le b 1)
  have := h.lower
  have := h.upper
  have := h.base
  rw [Chart.positive] at eq
  rw [radius,Nat.mul_assoc]
  omega

/-- The first output is below Y. Together with its lower bound this
controls both sides of the chart for every remaining input. -/
theorem distance (l : t+1 ≤ j) (u : j ≤ Y+20*b) :
    (Y:Int) ≤ x j+↑((j-t+1)*radius b k : Nat) ∧
      x j ≤ (Y:Int)+↑((j-t+1)*radius b k : Nat) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [show j+1-t+1=(j-t+1)+1 by omega,Nat.succ_mul]
    by_cases entry : t=j
    · subst j
      have first := h.above
      have drop := h.fall
      have step := h.move (Nat.le_refl _) u (by omega) h.inside
      omega
    have prev := ih (by omega) (by omega)
    have small := h.span (by omega : t ≤ j) (by omega)
    have step := h.move (by omega : t ≤ j) u (by omega) (by omega)
    omega

theorem near (l : t ≤ j) (u : j ≤ Y+20*b) :
    (Y:Int) ≤ x j+↑(b^k : Nat) ∧ x j < (Y:Int)+↑(b^k : Nat) := by
  by_cases eq : t=j
  · subst j
    exact ⟨by have := h.above; omega,h.inside⟩
  have := h.distance (by omega : t+1 ≤ j) u
  have := h.span l u
  omega

theorem nonneg (l : t ≤ j) (u : j ≤ Y+20*b) : 0 ≤ x j := by
  have := h.pivot.wide
  have := h.near l u
  omega

end Trial
end Classification.General.WideRecover
