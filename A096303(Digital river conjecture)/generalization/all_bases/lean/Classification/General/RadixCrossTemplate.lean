import Classification.General.RadixCrossDilate

/-! An absolute 24-knot template. Its inequalities are checked once, independently of the radix, the period, and the dilation. -/
namespace Classification.General.Radix
namespace Crossing
open Mass

variable {z : Weight} {b d v n k x y s t j i p m W M U q R : Nat}

def marks : List Nat :=
  [0,54,85,107,124,138,150,160,169,177,184,190,196,201,206,210,214,218,222,225,228,231,234,237,239]

def reference (i : Nat) := marks[min i 24]?.getD 0

def unitScale : Nat := 5354228880

set_option maxRecDepth 4096 in
theorem reference_check :
    (List.range 24).all (fun i =>
      decide (reference i≤reference (i+1) ∧ reference (i+1)≤239 ∧
        baseCheck (reference i) (reference (i+1)) ∧ i+1∣unitScale))=true := by
  decide +kernel

theorem reference_step (lt : i<24) :
    reference i≤reference (i+1) ∧ reference (i+1)≤239 ∧
      baseCheck (reference i) (reference (i+1)) ∧ i+1∣unitScale :=
  of_decide_eq_true (List.all_eq_true.mp reference_check _ (List.mem_range.mpr lt))

theorem reference_scale : Scale 24 unitScale := by
  constructor
  rintro (_|i) pos le
  · omega
  exact (reference_step (by omega : i<24)).2.2.2

theorem reference_curve (pos : 0<s) (size : 80*s≤k) (large : 12*k≤b)
    (width : m≤k) (pay : k*(k-1)^p≤k^p) :
    Curve b m p (s*239) 24 (fun i => s*reference i) := by
  constructor
  · change s*0=0;omega
  · intro i
    apply Nat.mul_le_mul_left
    by_cases lt : i<24
    · exact (reference_step lt).1
    unfold reference
    rw [Nat.min_eq_right (by omega : 24≤i),Nat.min_eq_right (by omega : 24≤i+1)]
    exact Nat.le_refl _
  · rintro (_|i) le
    · change s*0≤s*239;omega
    exact Nat.mul_le_mul_left _ (reference_step (by omega : i<24)).2.1
  intro i lt
  obtain ⟨_,upper,test,_⟩ := reference_step lt
  have := Nat.mul_le_mul_left s upper
  exact valid_at test pos size large width pay (by omega)

theorem area_scale (τ : Nat → Nat) (R q d s : Nat) :
    area (fun i => s*τ i) R q (s*d)=s*area τ R q d := by
  induction q with
  | zero => simp [area]
  | succ q ih =>
    have join : max (s*τ q) (s*d)=s*max (τ q) d := by
      rcases Nat.le_total (τ q) d with le|le
      · rw [Nat.max_eq_right le,Nat.max_eq_right (Nat.mul_le_mul_left _ le)]
      rw [Nat.max_eq_left le,Nat.max_eq_left (Nat.mul_le_mul_left _ le)]
    rw [area,area,ih,join,← Nat.mul_sub,Nat.mul_assoc,Nat.mul_add]

theorem total_scale (τ : Nat → Nat) (R q j s : Nat) :
    total (fun i => s*τ i) R q j=s*total τ R q j := by
  simp only [total,value,area_scale,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm j s]

set_option maxRecDepth 4096 in
theorem reference_total : total reference unitScale 24 2=788377817720 := by
  decide +kernel
end Crossing

end Classification.General.Radix
