import Classification.General.RadixCrossBudget

/-! Sum the discrete knot inequalities without division losses. The two upper bounds on the first value retain the choice between the half factor and the measured first threshold. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

variable {τ : Nat → Nat}

def total (τ : Nat → Nat) (R q i : Nat) := τ i*R+i*value τ R q i

def tailSum (R : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tailSum R n+R/(n+2)

structure Scale (q R : Nat) : Prop where
  exactDiv : ∀ i, 1≤i → i≤q → i∣R

def Budget (τ : Nat → Nat) (R q : Nat) :=
  ∀ i, value τ R q (i+1)≤(τ (i+1)-τ i+2)*R

namespace Knots
variable (law : Knots b D allow L τ)
include law

theorem half (input : Budget τ R q) (pos : 0<q) :
    2*value τ R q 1≤value τ R q 0+2*R := by
  have bound := input 0
  rw [Nat.zero_add,law.zero,Nat.sub_zero,Nat.add_mul] at bound
  rw [law.first pos];omega

theorem decrease (scale : Scale q R) (input : Budget τ R q)
    (pos : 1≤i) (le : i≤q) :
    i*value τ R q i+2*R≤value τ R q 1+i*(2*R) := by
  induction i with
  | zero => omega
  | succ j ih =>
    by_cases start : j=0
    · subst j;simp
    have prior := ih (by omega) (by omega)
    have exc := law.exchange (by omega : 1≤j) le (scale.exactDiv _ (by omega) (by omega))
    have bound := input j
    rw [Nat.add_mul] at bound
    rw [Nat.succ_mul j,Nat.succ_mul j];omega

theorem term (scale : Scale q R) (input : Budget τ R q)
    (pos : 1≤i) (le : i≤q) :
    R*value τ R q i+R/i*(2*R)≤R/i*value τ R q 1+R*(2*R) := by
  have bound := Nat.mul_le_mul_left (R/i) (law.decrease scale input pos le)
  rwa [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc _ i,
    Nat.div_mul_cancel (scale.exactDiv _ pos le)] at bound

theorem add_term (scale : Scale q R) (pos : 1≤i) (lt : i<q) :
    total τ R q (i+1)=total τ R q i+value τ R q (i+1) := by
  have eq := law.exchange pos lt (scale.exactDiv _ pos (Nat.le_of_lt lt))
  have := law.step i
  rw [Nat.sub_mul] at eq
  have := Nat.mul_le_mul_right R this
  rw [total,total,Nat.succ_mul];omega

theorem harmonic (scale : Scale q R) (input : Budget τ R q) (le : j+1≤q) :
    R*total τ R q (j+1)+tailSum R j*(2*R)≤
      R*value τ R q 0+tailSum R j*value τ R q 1+j*(R*(2*R)) := by
  induction j with
  | zero =>
    have first : total τ R q 1=value τ R q 0 := by
      rw [total,Nat.one_mul,law.first (by omega)];omega
    simp [tailSum,first]
  | succ j ih =>
    have prior := ih (by omega)
    have term := law.term scale input (by omega : 1≤j+2) le
    rw [show j.succ+1=j+1+1 by rfl,law.add_term scale (by omega : 1≤j+1) le,tailSum,
      Nat.mul_add R,Nat.add_mul,Nat.add_mul,Nat.succ_mul j,show j+1+1=j+2 by rfl]
    omega
end Knots
end Crossing

end Classification.General.Radix
