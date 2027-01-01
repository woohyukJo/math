import Classification.General.PreFamilyPivot

/-! A reverse bound keeps a cell above its previous spatial neighbour. The same calculation after a hit gives the initial bound for the next cell. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k n l m i j J V K L d w t lo u v R M H s r q a T W S f : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace March

namespace Segment
variable (h : Segment b k g j q p x)
include h

theorem control (l : (b-1)*(k+1)≤L) (start : Nat) :
    PreNext.Control b k L start (b^k) (z b k j q x) := by
  intro i _ hi old
  rw [h.update hi]
  have := digits_power_bound h.hb hi
  have := h.clock
  have := h.cost
  rw [Nat.mul_succ] at l
  refine ⟨by intro;omega,?_⟩
  intro neg
  have val := h.below old neg
  rw [Nat.mul_succ] at val
  omega

theorem floor (st : PreNext.Stage b a allow T W k)
    (low : -(3:Int)*↑((b-1)*(k+1):Nat) ≤ 2*z b k j q x 0) (hi : i≤b^k) :
    -↑(b^(k+1):Nat) ≤ z b k j q x i := by
  have := st.sizes
  have l : (b-1)*(k+1)≤2*((b-1)*(k+1)) := by omega
  have := (h.control l 0).safe h.hb (st.reverse _ l) (by omega) (by omega)
    (Nat.le_refl _) (Nat.zero_le i) hi
  omega

theorem hit (st : PreNext.Stage b a allow T W k)
    (hi : i≤b^k) (atLevel : 0≤z b k j q x i) :
    -(3:Int)*↑((b-1)*(k+1):Nat) ≤ 2*z b k j q x (b^k) := by
  have := st.sizes
  have := (h.control (Nat.le_refl _) i).safe h.hb (st.reverse _ (Nat.le_refl _))
    (by omega) (by omega) (Nat.le_refl _) hi (Nat.le_refl _)
  omega

theorem step (fits : j+q<b) (time : t<b^k) (l : -↑(b^(k+1):Nat)≤z b k j q x t)
    (u : z b k j q x t<↑(b^(k+1):Nat)) :
    z b k j q x (t+1) = PreNext.step b (k+1) (g+q) t (z b k j q x t) := by
  rw [h.update time,PreNext.step]
  split
  · rename_i high
    have small : (z b k j q x t).toNat<b^(k+1) := by omega
    have digit := digits_prefix h.hb (j+q) _ _ small
    rw [digits_small h.hb _ fits,show (j+q)*b^(k+1)+(z b k j q x t).toNat=
      x (j*b^k+t) by unfold z at high ⊢;omega] at digit
    rw [Chart.positive,Int.toNat_of_nonneg high]
    omega
  next neg =>
    have := h.below l (by omega)
    omega

omit h in
theorem translate (i : Nat) :
    z b k j (q+1) x i=z b k j q x i-↑(b^(k+1):Nat) := by
  rw [z,z,← Nat.add_assoc,Nat.succ_mul];omega

omit h in
theorem close : z b k j (q+1) x (b^k)=z b k (j+1) q x 0 := by
  unfold z
  rw [Nat.add_zero ((j+1)*b^k),Nat.succ_mul j,show j+(q+1)=j+1+q by omega]
end Segment
end March

end Classification.General.PreFast
