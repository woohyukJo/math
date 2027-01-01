import Classification.General.PreFamilyTrack

/-! Reach a prescribed simple target no later than the step after its deadline. Only the first matched cut is required as input. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k n l m i j J V K L d w t lo u v R M H s r q a T W S f : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace March

theorem walk (st : PreNext.Stage b a allow T W k)
    (rate : Track b k (g+q) allow) (ok : allow p)
    (top : j+q≤b) (le : i≤j)
    (run : ExactPortion b g (i*b^k) (j*b^k) x)
    (tag : PortionPhase b g (i*b^k) (j*b^k) x p)
    (start : Start b k i q x) : Start b k j q x := by
  induction j with
  | zero => rwa [show i=0 by omega] at start
  | succ j ih =>
    by_cases here : i=j+1
    · rwa [here] at start
    have left := Nat.mul_le_mul_right (b^k) (by omega : i≤j)
    have right := Nat.mul_le_mul_right (b^k) (show j≤j+1 by omega)
    have cost := rate.cost
    have one : Segment b k g j q p x := ⟨st.hb,cost,by omega,by omega,tag _ left right,
      run.restrict left (Nat.le_refl _)⟩
    exact one.advance (by omega) ok st rate (ih (by omega) (by omega)
      (run.restrict (Nat.le_refl _) right) (tag.restrict (Nat.le_refl _) right))

theorem repair (hb : 2≤b) (limit : 2*fee b+2*b≤(b-1)*(k+1))
    (digit : j<b) (prior : -↑(fee b)≤z b k j q x 0)
    (step : (x (j*b^k+1):Int)=Chart.positive b g (j*b^k) (x (j*b^k))) :
    (j+q)*b^(k+1) ≤ x (j*b^k) ∨ (j+q)*b^(k+1) ≤ x (j*b^k+1) := by
  by_cases done : (j+q)*b^(k+1) ≤ x (j*b^k)
  · exact .inl done
  right
  have m : 0<j+q := by
    by_cases eq : j+q=0
    · rw [eq,Nat.zero_mul] at done;omega
    omega
  have pow : (b-1)*(k+1)≤b^(k+1) := by
    have := Nat.mul_le_mul_left b (show k+1≤b^k from pow_grows hb k)
    rw [Nat.pow_succ']
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le b 1)) this
  let v := (j+q)*b^(k+1)-1-x (j*b^k)
  rw [z,Nat.add_zero] at prior
  have small : v<b^(k+1) := by unfold v;omega
  have dig := digits_complement hb (k+1) v small
  have low := digits_prefix hb (j+q-1) (k+1) (b^(k+1)-1-v) (by omega)
  have eq : (j+q)*b^(k+1)=(j+q-1)*b^(k+1)+b^(k+1) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel m]
  rw [show (j+q-1)*b^(k+1)+(b^(k+1)-1-v)=x (j*b^k) by unfold v;omega] at low
  rw [Chart.positive,digits_shift hb,digits_small hb j digit] at step
  have := digits_le_value hb v
  have : v≤fee b := by unfold v;omega
  omega

theorem reach (st : PreNext.Stage b a allow T W k)
    (rate : Track b k (g+q) allow) (ok : allow p)
    (top : j+q≤b) (digit : j<b) (le : i<j)
    (run : ExactPortion b g (i*b^k) (j*b^k+1) x)
    (tag : PortionPhase b g (i*b^k) (j*b^k+1) x p)
    (start : Start b k i q x) :
    ∃ t, i*b^k≤t ∧ t≤j*b^k+1 ∧ (j+q)*b^(k+1)≤x t := by
  cases j with
  | zero => omega
  | succ j =>
    have left := Nat.mul_le_mul_right (b^k) (show i≤j from Nat.le_of_lt_succ le)
    have right := Nat.mul_le_mul_right (b^k) (show j≤j+1 by omega)
    have w := walk st rate ok (by omega : j+q≤b) (by omega : i≤j)
      (run.restrict (Nat.le_refl _) (by omega)) (tag.restrict (Nat.le_refl _) (by omega)) start
    have one : Segment b k g j q p x :=
      ⟨st.hb,rate.cost,by omega,by omega,tag _ left (by omega),run.restrict left (by omega)⟩
    rcases one.march (by omega) ok st rate w with ⟨t,lt,hit⟩|small
    · rw [z] at hit
      rw [Nat.succ_mul,show j+1+q=j+(q+1) by omega]
      exact ⟨j*b^k+t,by omega,by omega,by omega⟩
    rcases repair st.hb rate.room digit small (run _ (by omega) (by omega)) with u|u
    · exact ⟨_,by omega,by omega,u⟩
    exact ⟨_,by omega,by omega,u⟩
end March

end Classification.General.PreFast
