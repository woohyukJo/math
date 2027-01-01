import Classification.General.RadixCrossArea
import Classification.General.RadixCrossDelay

/-! A minimizing run supplies a smaller-scale bound at its first knot. The last argument is already at least b-2, so the terminal potential vanishes. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

variable {τ : Nat → Nat}

def value (τ : Nat → Nat) (R q i : Nat) := area τ R q (τ i)

namespace Knots
variable (law : Knots b D allow L τ)
include law

theorem next_bound (hb : 2≤b) (rotate : ∀ k, N≤k → Rotates (b^k) allow)
    (peak : LinearPeak b D K allow) (cap : L+2≤b) (R q i : Nat) :
    value τ R q (i+1)≤(τ (i+1)-τ i+2)*R := by
  by_cases stopped : L≤τ (i+1)
  · rw [value,law.empty R (Nat.le_trans (law.le q) stopped)]
    exact Nat.zero_le _
  obtain ⟨v,y,hit,eq,bound⟩ := law.witness (i:=i) (by omega)
  have upper := hit.total hb rotate peak (by omega) (by omega) (law.potential q R)
  rw [show D+↑(τ (i+1))-D=↑(τ (i+1)) by omega,Int.toNat_ofNat,Nat.add_zero,
    law.empty R (by have := law.le q;omega : τ q≤τ (i+1)+b-1-v),Nat.zero_add] at upper
  exact Nat.le_trans upper (Nat.mul_le_mul_right _ (by omega))

theorem origin (tr : Reaches b W M A allow) (hb : 2≤b)
    (rotate : ∀ k, N≤k → Rotates (b^k) allow) (peak : LinearPeak b D K allow)
    (base : D≤A) (short : W<b) (cap : L+M+1≤(A-D).toNat+b) (R q : Nat) :
    value τ R q 0≤((A-D).toNat+W+M+1)*R := by
  have pot := law.potential q R
  have bound := tr.total hb rotate peak base short pot
  rw [law.empty R (by have := law.le q;omega : τ q≤(A-D).toNat+b-1-M),Nat.zero_add] at bound
  have rise (i : Nat) : area τ R q 0≤area τ R q i+i*R := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := law.unit R q (by rw [law.zero];omega : τ 0≤i)
      rw [weight,show max 0 1=1 by decide,Nat.div_one] at step
      rw [Nat.succ_mul];omega
  have le := rise ((A-D).toNat+W)
  rw [value,law.zero,show (A-D).toNat+W+M+1=(A-D).toNat+W+(M+1) by omega,Nat.add_mul _ (M+1)]
  omega

theorem exchange (iPos : 1≤i) (fit : i<q) (div : i∣R) :
    i*value τ R q i=i*value τ R q (i+1)+(τ (i+1)-τ i)*R := by
  rw [value,value,law.interval R fit,Nat.mul_add,Nat.mul_left_comm i (τ (i+1)-τ i),
    weight,Nat.max_eq_left iPos,Nat.mul_div_cancel' div]

theorem first (pos : 0<q) :
    value τ R q 0=value τ R q 1+τ 1*R := by
  rw [value,value,law.interval R pos,law.zero,Nat.sub_zero,weight,show max 0 1=1 by decide,
    Nat.div_one]
end Knots
end Crossing

end Classification.General.Radix
