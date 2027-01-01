import Classification.General.RadixCrossRebate

/-! Lift the 24-knot template by raising positive thresholds. The area at every positive knot is unchanged by this translation. -/
namespace Classification.General.Radix
namespace Crossing
open Mass

variable {z : Weight} {b d v n k x y s t j i p m W M U q R a h l : Nat}

def lifted (s h i : Nat) := if i=0 then 0 else s*reference i+h

theorem reference_mono (i : Nat) : reference i≤reference (i+1) := by
  by_cases low : i<24
  · exact (reference_step low).1
  unfold reference
  rw [Nat.min_eq_right (by omega : 24≤i),Nat.min_eq_right (by omega : 24≤i+1)]
  exact Nat.le_refl _

theorem reference_pos (i : Nat) : 1≤reference (i+1) := by
  induction i with
  | zero => decide
  | succ i ih => exact Nat.le_trans ih (reference_mono _)

theorem lifted_curve (pos : 0<s) (size : 80*s≤k) (large : 12*k≤b)
    (width : m≤80*s) (pay : k*(k-1)^p≤k^p) :
    Curve b m p (s*239+m/2) 24 (lifted s (m/2)) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i
    have := Nat.mul_le_mul_left s (reference_mono i)
    unfold lifted;split <;> split <;> omega
  · rintro (_|i) le
    · exact Nat.zero_le _
    rw [lifted,if_neg (by omega)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (reference_step (by omega : i<24)).2.1) _
  intro i lt
  have cal := calibrated (by omega : 41≤k) large (by omega : m≤k) pay
  refine .inr ⟨_,cal,?_⟩
  cases i with
  | zero =>
    change Timing.Strict b _ (signedRate _ (s*54+m/2-1) m) (s*54+m/2-0+1) 0
    rw [Nat.sub_zero]
    exact first_bonus pos size large width
  | succ i =>
    have first := reference_pos (i+1)
    obtain ⟨_,high,test,_⟩ := reference_step lt
    let y := reference (i+1+1)
    have small : y≤239 := high
    have limit : s*y+1≤b := by have := Nat.mul_le_mul_left s small;omega
    have old := strict_of_powers cal.valid (by omega : s*y-1≤b)
      (by omega : s*y-s*reference (i+1)+1≤b) (decay (by omega : 2≤k) large)
      (expand test pos size limit) 0
    have enough : 1≤s*y := Nat.mul_pos pos first
    change Timing.Strict b _ (signedRate _ (s*y+m/2-1) m)
      (s*y+m/2-(s*reference (i+1)+m/2)+1) 0
    rw [Nat.add_sub_add_right,show s*y+m/2-1=s*y-1+m/2 by omega]
    exact raise cal.valid old (by omega)

theorem lifted_value (s h R q t : Nat) :
    area (lifted s h) R q (s*t+h)=s*area reference R q t := by
  induction q with
  | zero => simp [area]
  | succ q ih =>
    have eq : max (lifted s h q) (s*t+h)=s*max (reference q) t+h := by
      cases q with
      | zero =>
        change max 0 (s*t+h)=s*max 0 t+h
        simp
      | succ q =>
        rw [lifted,if_neg (by omega)]
        rcases Nat.le_total (reference (q+1)) t with le|le
        · rw [Nat.max_eq_right le,Nat.max_eq_right
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)]
        rw [Nat.max_eq_left le,Nat.max_eq_left
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)]
    rw [area,area,ih,eq,show lifted s h (q+1)=s*reference (q+1)+h by rfl,
      Nat.add_sub_add_right,← Nat.mul_sub,Nat.mul_assoc,Nat.mul_add]

theorem lifted_total (s h : Nat) :
    total (lifted s h) unitScale 24 2=s*788377817720+h*unitScale := by
  rw [← reference_total,total,total,value,value,
    show lifted s h 2=s*reference 2+h by rfl,lifted_value,Nat.add_mul,Nat.mul_add,
    Nat.mul_left_comm 2 s,Nat.mul_assoc]
  omega
end Crossing

end Classification.General.Radix
