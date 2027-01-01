import Classification.General.PreFamilyInterval

/-! Arithmetic of the outer choice. The word has length b^(h+1) and the final position is close to b^h after translation. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r Z C A : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace Sync

def pivot (b h d : Nat) := (b-d)*b^(h+1)
def centre (b h d : Nat) := (b-1)*h+(b-d)+pivot b h d-b^h
def floor (b h d k : Nat) := (b-1)*h+(b-d)+pivot b h d-(b-1)*k

structure Room (b h d g C V : Nat) : Prop where
  base : 128≤b
  digit : 1≤d
  top : d<b
  small : g≤b
  error : C*(h+1)+4*(b*(h+2)) ≤ V
  wide : 20*b*V≤b^h

namespace Room
variable (a : Room b h d g C V)
include a

theorem limits : b≤V ∧ C*(h+1)+4*(b*(h+2))≤V ∧ 20*(b*V)≤b^h := by
  have cost := a.error
  have big := a.wide
  rw [Nat.mul_assoc] at big
  have := Nat.le_mul_of_pos_right b (by omega : 0<h+2)
  omega

theorem pivot_bounds : 2*b^h ≤ pivot b h d ∧ pivot b h d≤b^(h+2) := by
  have := a.base
  have := a.top
  have l := Nat.le_mul_of_pos_left (b^(h+1)) (by omega : 0<b-d)
  have t := Nat.mul_le_mul_right (b^(h+1)) (Nat.sub_le b d)
  rw [← Nat.pow_succ'] at t
  unfold pivot
  refine ⟨Nat.le_trans ?_ l,t⟩
  rw [Nat.pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

theorem large : (b-1)*(4*V)+V ≤ centre b h d := by
  have := a.limits
  have := a.base
  have := a.pivot_bounds
  have := Nat.le_mul_of_pos_left V (by omega : 0<b)
  have w := Nat.mul_le_mul_right V (Nat.sub_le b 1)
  rw [Nat.mul_left_comm _ 4]
  unfold centre;omega

theorem kbig (ord : Orders b (centre b h d) V k) : 4*V≤k := by
  have := a.large
  have := a.base
  exact Nat.le_of_mul_le_mul_left (by unfold Orders at ord;omega :
    (b-1)*(4*V)≤(b-1)*k) (by omega)

theorem balance (ord : Orders b (centre b h d) V k) :
    floor b h d k+(b-1)*k=(b-1)*h+(b-d)+pivot b h d ∧
    floor b h d k≤b^h ∧ b^h≤floor b h d k+5*V ∧
    4*b*(b^h-floor b h d k) ≤ b^h := by
  have := a.limits
  have := a.base
  have := a.pivot_bounds
  have := Nat.le_mul_of_pos_left V (by omega : 0<b)
  unfold Orders centre at ord
  have e : b^h≤floor b h d k+5*V := by unfold floor;omega
  refine ⟨by unfold floor;omega,by unfold floor;omega,e,?_⟩
  have z := Nat.mul_le_mul_left b (by omega : b^h-floor b h d k≤5*V)
  rw [Nat.mul_left_comm b 5] at z
  rw [Nat.mul_assoc];omega

theorem close (eq : u+1+w=pivot b h d) (near : w≤b^h+C*(h+1))
    (above : b^h≤w+C*(h+1)) : Close b g (centre b h d) V u := by
  have := a.limits
  have := a.base
  have := a.small
  have := a.pivot_bounds
  have := digits_power_bound (by omega : 2≤b) (by omega : u<b^(h+2))
  have := Nat.mul_le_mul_right (h+2) (Nat.sub_le b 1)
  have := Nat.le_mul_of_pos_right b (by omega : 0<h+2)
  have := Nat.mul_le_mul (Nat.sub_le b 1) (by omega : h≤h+2)
  unfold Close centre charge;omega
end Room
end Sync

end Classification.General.PreFast
