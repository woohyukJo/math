import Classification.General.RadixCrossKnots

/-! An exact discrete substitute for the piecewise linear integral. R is arbitrary and can be taken divisible by each denominator when exact harmonic identities are needed. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

variable {τ : Nat → Nat}

def weight (R i : Nat) := R/max i 1

def area (τ : Nat → Nat) (R : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j+1, t => area τ R j t+(τ (j+1)-max (τ j) t)*weight R j

theorem anti (τ : Nat → Nat) (R q : Nat) (le : t≤u) : area τ R q u≤area τ R q t := by
  induction q with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [area,area]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (by omega))

namespace Knots
variable (law : Knots b D allow L τ)
include law

theorem empty (R : Nat) (fit : τ q≤t) : area τ R q t=0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have := ih (Nat.le_trans (law.step q) fit)
    rw [area,this,Nat.sub_eq_zero_of_le (by omega : τ (q+1)≤max (τ q) t),Nat.zero_mul]

theorem interval (R : Nat) (lt : i<q) :
    area τ R q (τ i)=area τ R q (τ (i+1))+(τ (i+1)-τ i)*weight R i := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [area,area]
    by_cases eq : i=q
    · subst q
      have le := law.step i
      rw [law.empty R (Nat.le_refl _),law.empty R le,Nat.max_self,Nat.max_eq_right le,
        Nat.sub_self,Nat.zero_mul,Nat.add_zero]
    have le := law.mono (by omega : i+1≤q)
    have lo := law.step i
    rw [Nat.max_eq_left (Nat.le_trans lo le),Nat.max_eq_left le,ih (by omega)]
    omega

theorem unit (R q : Nat) (fit : τ n≤t) :
    area τ R q t≤area τ R q (t+1)+weight R n := by
  induction q with
  | zero => exact Nat.zero_le _
  | succ q ih =>
    rw [area,area]
    by_cases far : t<τ q
    · rw [Nat.max_eq_left (Nat.le_of_lt far),Nat.max_eq_left far];omega
    have right : τ q≤t := by omega
    rw [law.empty R right,law.empty R (by omega : τ q≤t+1),
      Nat.max_eq_right right,Nat.max_eq_right (by omega : τ q≤t+1)]
    by_cases high : t<τ (q+1)
    · have small : n≤q := by
        apply Nat.le_of_not_gt;intro bad
        have := law.mono (by omega : q+1≤n);omega
      have le : weight R q≤weight R n :=
        Nat.div_le_div_left (by omega : max n 1≤max q 1) (by omega)
      rw [show τ (q+1)-t=τ (q+1)-(t+1)+1 by omega,Nat.succ_mul]
      omega
    rw [Nat.sub_eq_zero_of_le (by omega : τ (q+1)≤t),Nat.zero_mul];omega

theorem potential (q R : Nat) : Potential b D allow R (area τ R q) := by
  refine ⟨fun h => anti τ R q h,?_⟩
  intro d n x run le
  have fit := Nat.le_trans (law.min n d (.inr run)) le
  have all (j : Nat) : area τ R q x≤area τ R q (x+j)+j*weight R n := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step := law.unit R q (by omega : τ n≤x+j)
      rw [Nat.succ_mul,show x+j.succ=x+j+1 by omega];omega
  have total : n*weight R n≤R :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left n 1)) (Nat.mul_div_le _ _)
  exact Nat.le_trans (all n) (Nat.add_le_add_left total _)
end Knots
end Crossing

end Classification.General.Radix
