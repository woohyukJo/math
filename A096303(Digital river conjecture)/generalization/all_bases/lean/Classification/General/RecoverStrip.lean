import Classification.General.RecoverSize
import Classification.General.Projection

/-! A signed comparison run after detachment. The first translated
output lies below W. Subsequent steps can cross W in either direction.
The actual height and its translate both stay in the digit chart. -/
namespace Classification.General.Recover

open Projection

structure Run (r : Obstruction.Row) (a : Int) (E R k W t i η : Nat)
    (x : Nat → Int) : Prop where
  pivot : Pivot r.b k W
  lower : -↑(r.b/4 : Nat) ≤ a
  upper : a ≤ 2
  horizon : E ≤ r.b^3
  delay : R ≤ 2*r.b
  early : t < W
  late : W ≤ t+((r.b-1)*k+E)
  shift : η < r.b
  positive : 0 ≤ x t
  above : (W:Int) ≤ x t + η
  inside : x t + η < (W:Int) + ↑(r.b^k : Nat)
  fallen : x (t+1) + η < (W : Int)
  normal : Chart.Normal r.b (a+η) ⟨t,x t⟩ ↑(2^i*r.x : Nat)
  rule : ∀ j, t ≤ j → j < W+R → 0 ≤ x j →
    x (j+1) = Chart.positive r.b (a+η) j (x j).toNat

def deficit (W η : Nat) (x : Nat → Int) (j : Nat) : Int := W-1-x j-(η:Int)

namespace Run

variable {r : Obstruction.Row} {a : Int} {E R k W t i η j : Nat}
  {x : Nat → Int} (h : Run r a E R k W t i η x)

include h

theorem enough : (r.b-1)*k + 1 + 2*r.b ≤ radius r.b k := by
  have hk := h.pivot.high
  have hb := h.pivot.base
  have le := Nat.mul_le_mul_left r.b hk
  have sub := Nat.mul_le_mul_right k (Nat.sub_le r.b 1)
  unfold radius
  rw [Nat.mul_assoc]
  omega

theorem small : window r.b k E R < r.b^k :=
  space h.pivot.base h.horizon h.delay h.pivot.high

theorem duration : (r.b-1)*k+E+R+1 < r.b^k := by
  have pos : 0 < radius r.b k := by have := h.enough; omega
  have bound := Nat.le_mul_of_pos_right (r.b*k+E+R+1) pos
  have small := h.small
  unfold window at small
  have := Nat.mul_le_mul_right k (Nat.sub_le r.b 1)
  omega

theorem short (l : t ≤ j) (u : j ≤ W+R) :
    (j-t+1)*radius r.b k < r.b^k := by
  have := Nat.mul_le_mul_right k (Nat.sub_le r.b 1)
  have := h.late
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (by omega : j-t+1 ≤ r.b*k+E+R+1)) h.small

theorem clock (l : t ≤ j) (u : j ≤ W+R) :
    W ≤ j+r.b^k ∧ j < W+r.b^k := by
  have := h.late
  have := h.duration
  omega

theorem move (l : t ≤ j) (u : j < W+R) (low : (W:Int) ≤ x j + ↑(r.b^k : Nat))
    (high : x j < (W:Int)+↑(r.b^k : Nat)) :
    x j ≤ x (j+1)+↑(radius r.b k) ∧ x (j+1) ≤ x j+↑(radius r.b k) := by
  have size := h.pivot.wide
  have nz : 0 ≤ x j := by omega
  have count := h.pivot.span (t:=(x j).toNat) (by omega) (by omega)
  have times := h.clock l (Nat.le_of_lt u)
  have cost := h.pivot.span times.1 times.2
  have eq := h.rule _ l u nz
  unfold Chart.positive at eq
  have := h.lower
  have := h.upper
  have := h.shift
  have := h.enough
  have := h.pivot.base
  omega

theorem distance (l : t+1 ≤ j) (u : j ≤ W+R) :
    (W:Int) ≤ x j+↑((j-t+1)*radius r.b k : Nat) ∧
      x j+η ≤ (W:Int)+↑((j-t+1)*radius r.b k : Nat) := by
  have late := h.late
  have fall := h.fallen
  have early := h.early
  induction j with
  | zero => omega
  | succ j ih =>
    rw [show j+1-t+1 = (j-t+1)+1 by omega,Nat.succ_mul]
    by_cases entry : t=j
    · subst j
      have sh := h.shift
      have cost := h.enough
      have small := h.short (Nat.le_refl _) (by omega)
      rw [Nat.sub_self,Nat.zero_add,Nat.one_mul] at small ⊢
      have above := h.above
      have m := h.move (Nat.le_refl t) (by omega) (by omega) (by have := h.inside; omega)
      omega
    have prev := ih (by omega) (by omega)
    have size := h.short (by omega : t ≤ j) (by omega)
    have m := h.move (by omega : t ≤ j) u (by omega) (by omega)
    omega

theorem near (l : t ≤ j) (u : j ≤ W+R) :
    (W:Int) ≤ x j+↑(r.b^k : Nat) ∧ x j+η < (W:Int)+↑(r.b^k : Nat) := by
  have cap := h.short l u
  by_cases eq : t=j
  · subst j
    rw [Nat.sub_self,Nat.zero_add,Nat.one_mul] at cap
    have := h.enough
    have := h.shift
    have := h.above
    exact ⟨by omega,h.inside⟩
  have := h.distance (by omega : t+1 ≤ j) u
  omega

theorem nonneg (l : t ≤ j) (u : j ≤ W+R) : 0 ≤ x j := by
  have := h.pivot.wide
  have := h.near l u
  omega

theorem norm (l : t ≤ j) (u : j ≤ W+R) :
    Chart.Normal r.b (a+η) ⟨j,x j⟩ ↑(2^i*r.x : Nat) := by
  have seg : ExactPortion r.b (a+η) t (W+R) (fun s => (x s).toNat) := by
    intro s ls us
    rw [Int.toNat_of_nonneg (h.nonneg (by omega) us)]
    exact h.rule _ ls us (h.nonneg ls (by omega))
  have tag := seg.phase h.pivot.hb (p:=↑(2^i*r.x : Nat))
    (by rw [Int.toNat_of_nonneg h.positive]; exact h.normal) j l u
  rwa [Int.toNat_of_nonneg (h.nonneg l u)] at tag

end Run
end Classification.General.Recover
