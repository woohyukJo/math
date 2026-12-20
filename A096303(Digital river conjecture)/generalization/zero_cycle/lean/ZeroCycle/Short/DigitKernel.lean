import ZeroCycle.Short.SeedCost
namespace ZeroCycle.Short

/-- Four base-b digits. Every use is restricted to inputs below b^4. -/
def ds (b x : Nat) := x%b+x/b%b+x/b/b%b+x/b/b/b
def fx (b x : Nat) := x+ds b x

namespace Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem ds_eq (x : Nat) (h : x<b^4) : ds b x=R.s x := by
  have t : x/b/b/b<b := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← Nat.mul_assoc]
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.mul_pos R.pos R.pos) R.pos)).mpr
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_two] at h
    rwa [Nat.mul_comm b]
  rw [R.s_div x,R.s_div (x/b),R.s_div (x/b/b),R.small _ t]
  unfold ds
  omega

theorem fx_eq (x : Nat) (h : x<b^4) : fx b x=R.F x := by unfold fx F;rw [R.ds_eq _ h]

theorem divPhase (x : Nat) : R.EqD x (x%D:Nat) :=
  ⟨(x/D:Nat),by have := Nat.div_add_mod x D;omega⟩

end Radix

def top (d y t : Nat) := y-((y+d*(t+1)-t)%d)
def boundF (d b y : Nat) :=
  if y < b^3 then fx b y
  else max (fx b y) (max (fx b (y-d)) (max (fx b (y-2*d)) (fx b (y-3*d))))

def upper (d b y t : Nat) := boundF d b (top d y t)

namespace Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem round (x y t : Nat) (u : x≤y) (p : R.EqD x t) :
    x≤top D y t ∧ R.EqD x (top D y t) := by
  have l := Nat.le_mul_of_pos_left (t+1) R.dPos
  let n := y+D*(t+1)-t
  have g := Nat.div_add_mod n D
  have q := Nat.mod_lt n R.dPos
  obtain ⟨m,e⟩ := p
  have w : R.EqD x ((y:Int)-(n%D:Nat)) := by
    refine ⟨m+(t+1:Nat)-(n/D:Nat),?_⟩
    rw [Int.mul_sub,Int.mul_add,← Int.natCast_mul,← Int.natCast_mul]
    unfold n at *;omega
  have a : (x:Int)≤(y:Int)-(n%D:Nat) := by
    by_cases z : (y:Int)-(n%D:Nat)<x
    · have := w.step z;omega
    omega
  change x≤y-n%D ∧ R.EqD x (y-n%D:Nat)
  exact ⟨by omega,by rwa [show ((y-n%D:Nat):Int)=(y:Int)-(n%D:Nat) by omega]⟩

theorem boundF_ok {x y : Nat} (p : R.EqD x y) (u : x≤y) (h : y<b^4) :
    R.F x≤boundF D b y := by
  unfold boundF
  rw [R.fx_eq y h]
  split
  next s => exact R.monotone p u s
  have t := R.lowDigits 4 x (by omega)
  rw [R.fx_eq _ (by omega),R.fx_eq _ (by omega),R.fx_eq _ (by omega)]
  have e : x=y ∨ x=y-D ∨ x=y-2*D ∨ x=y-3*D ∨ x+4*D≤y := by
    obtain ⟨m,z⟩ := p.symm
    have d := R.dPos
    by_cases q : m≥4
    · have := Int.mul_le_mul_of_nonneg_left q (by omega : 0≤(D:Int))
      omega
    by_cases l : m≤0
    · have := Int.mul_le_mul_of_nonneg_left l (by omega : 0≤(D:Int))
      rw [Int.mul_zero] at this;omega
    rcases (show m=1 ∨ m=2 ∨ m=3 by omega) with a|a|a <;> rw [a] at z <;> omega
  rcases e with rfl|e|e|e|e
  · omega
  · rw [e];omega
  · rw [e];omega
  · rw [e];omega
  unfold F;omega

theorem upper_ok {x y t : Nat} (p : R.EqD x t) (u : x≤y) (h : y<b^4) :
    R.F x≤upper D b y t := by
  obtain ⟨l,w⟩ := R.round _ _ _ u p
  exact R.boundF_ok w l (by unfold top;omega)

end Radix
end ZeroCycle.Short
