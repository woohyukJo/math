import Classification.General.PreExtractPrefix

/-! A selected height fits both the signed trace and a complemented five-digit prefix. The losses at the two ends are absorbed by the integral margins of the reset interval. -/
namespace Classification.General.PreFast.Extract
open Matched
open PreResetInner (Trace)
open Sync Prices
variable {b l h g d e M v j m J L i n t u q k V : Nat}
  {A π p : Int} {z y : Nat → Int} {allow : Int → Prop}

def Long (b l M : Nat) := 8≤l ∧ M≤l ∧ b^5+2≤l ∧ 1000*(b*(l+2))≤b^l

theorem long (hb : 128≤b) (M : Nat) : ∃ T, ∀ l≥T, Long b l M := by
  obtain ⟨n,grow⟩ := affine_pow (by omega : 2≤b) (1000*b) (1000*(b*2))
  refine ⟨n+M+b^5+10,?_⟩
  intro l high
  have large := grow l (by omega)
  rw [Nat.mul_assoc 1000 b l,← Nat.mul_add,← Nat.mul_add] at large
  exact ⟨by omega,by omega,by omega,by omega⟩

structure Scale (b l h d g M L : Nat) : Prop where
  base : 128≤b
  top : b≤256
  long : Long b l M
  low : 5≤d
  cap : d<b/3
  price : 2*g≤b+3
  lower : b^(l+1)≤2*h
  upper : h<b^(l+1)
  balance : L+(b-1)*h=Prices.centre b l d
  height : b^l≤L ∧ L≤(b-1)*b^l

namespace Scale
variable (a : Scale b l h d g M L)
include a

theorem wide : 16*(l+2)≤h ∧ b^5+2≤l ∧ M≤l ∧ 8≤l := by
  have := a.lower
  have := a.long
  have hb := a.base
  have q := Nat.le_mul_of_pos_left (l+2) (by omega : 0<b)
  have r := Nat.pow_le_pow_right (by omega : 0<b) (show l≤l+1 by omega)
  unfold Long at *
  omega

theorem error : 2*((b-1)*(l+1)+(b-d)+h/1000)≤L ∧ L+8*b*l≤b^(l+1) := by
  have := a.long.2.2.2
  have := a.height
  have := a.top
  have cap := Nat.mul_le_mul_right (b^l) a.top
  have gap := Nat.mul_le_mul_right (l+1) (Nat.sub_le b 1)
  have := a.upper
  have units : b*(l+2)=b*(l+1)+b := Nat.mul_succ _ _
  have := Nat.mul_le_mul_left b (by omega : l≤l+2)
  have eq : (b-1)*b^l+b^l=b^(l+1) := by
    rw [← Nat.succ_mul,show (b-1).succ=b by have := a.base;omega,← Nat.pow_succ']
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at cap
  rw [Nat.mul_assoc 8];omega

theorem room : (b^5+1)*b^(l+1)≤b^(2*l+1) ∧
    (b^5+1)*b^(l+1)≤h*h ∧ M*h<b^(2*l+1) ∧ h*h<b^(h-1) := by
  have hb := a.base
  have wide := a.wide
  have lower := a.lower
  have upper := a.upper
  have high := pow_grows (by omega : 2≤b) l
  have eq : b^l*b^(l+1)=b^(2*l+1) := by
    rw [← Nat.pow_add,show l+(l+1)=2*l+1 by omega]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← eq];exact Nat.mul_le_mul_right _ (by omega)
  · have := Nat.mul_le_mul (by omega : 2*(b^5+1)≤h) (Nat.le_refl h)
    have up := Nat.mul_le_mul_left (b^5+1) lower
    rw [Nat.mul_left_comm _ 2] at up
    rw [Nat.mul_assoc] at this
    omega
  · rw [← eq]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.le_of_lt upper) (by omega)
  · have lt := Nat.mul_lt_mul_of_lt_of_lt upper upper
    rw [← Nat.pow_add] at lt
    exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) (by omega))

theorem field : b^5<b^(h-1-(l+1)) ∧ b^(h-1-(l+1))*b^(l+1)=b^(h-1) := by
  have hb := a.base
  have := a.wide
  refine ⟨Nat.lt_of_lt_of_le (Nat.pow_lt_pow_succ (by omega : 2≤b)) ?_,?_⟩
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : l+1≤h-1)]
end Scale

end Classification.General.PreFast.Extract
