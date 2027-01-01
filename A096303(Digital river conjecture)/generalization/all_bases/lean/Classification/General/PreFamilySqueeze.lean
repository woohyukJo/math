import Classification.General.PreFamilyGeometry

/-! During the last eight words a nonnegative excess drops by a prescribed fixed amount. A negative excess can return only to a height linear in the short order. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r Z C A q e F S D T W : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace Sync

namespace Room
variable (a : Room b h d g C V) (ord : Orders b (centre b h d) V k)
include a ord

theorem cheap (fee : size b L≤k) (cap : u≤PreTerminal.entry b L k) :
    u≤size b L*k ∧ digits b u≤(b-1)*(2*h+3) ∧ u<b^(k+1) := by
  have hb := a.base
  have := a.deep ord
  have := Nat.le_mul_of_pos_left (h+2) (by omega : 0<b)
  have bound : u≤size b L*k := by
    apply Nat.le_trans cap
    rw [PreTerminal.entry,size,Nat.mul_assoc (L+1)]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_assoc,← Nat.mul_left_comm b 4]
    have := Nat.mul_lt_mul_of_pos_left (by omega : k+2<4*k) (by omega : 0<b)
    omega
  have lim := (a.height_limit ord).2
  have high := Nat.mul_le_mul (Nat.le_trans fee lim) lim
  rw [Nat.mul_mul_mul_comm,← Nat.pow_add] at high
  have z := Nat.mul_lt_mul_of_pos_right (by omega : 4*4<b)
    (Nat.pow_pos (n:=h+1+(h+1)) (by omega : 0<b))
  rw [← Nat.pow_succ',show (h+1+(h+1)).succ=2*h+3 by omega] at z
  have ht : u<b^(2*h+3) := by omega
  exact ⟨bound,digits_power_bound (by omega) ht,
    Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by omega) (by omega))⟩

omit ord in
theorem clock_cost (near : b^k≤t+8*b^(h+1)) (lt : t<b^k) :
    (b-1)*k ≤ digits b t+(b-1)*(h+2) := by
  have hb := a.base
  have eq := digits_complement (by omega : 2≤b) k t lt
  have hi := Nat.mul_le_mul_right (b^(h+1)) (by omega : 8≤b)
  rw [← Nat.pow_succ',show (h+1).succ=h+2 by rfl] at hi
  have := digits_power_bound (by omega : 2≤b) (by omega : b^k-1-t<b^(h+2))
  omega

theorem squeeze (long : 4≤h) (src : Tail b g k K L x) (fee : size b L≤k)
    (near : b^k≤t+8*b^(h+1)) (lt : t<b^k) :
    height b k x (t+1)≤↑(2*((b-1)*(h+1)):Nat) ∨
    height b k x (t+1)+↑(size b L)≤height b k x t := by
  have := a.base
  have := a.deep ord
  have := a.small
  have := a.long ord
  have inside : b^k+1≤t+b^(k-1) := by omega
  have high := (src.live t inside (by omega)).2
  have charge := a.clock_cost near lt
  have step := src.steps t inside lt
  unfold Chart.positive at step
  have low := Nat.mul_le_mul_right k (by omega : 1≤b-1)
  rw [Nat.one_mul] at low
  have w := Nat.mul_le_mul_right (h+2) (Nat.sub_le b 1)
  rw [Nat.mul_add (b-1) h 2,Nat.mul_two] at w
  rw [Nat.mul_add (b-1) h 2,Nat.mul_two] at charge
  rw [Nat.mul_succ (b-1) h]
  unfold height at *
  by_cases above : b^(k+1)≤x t
  · have l := a.cheap ord fee (by omega : x t-b^(k+1)≤PreTerminal.entry b L k)
    have digit := digits_prefix (by omega : 2≤b) 1 _ _ l.2.2
    rw [Nat.one_mul,Nat.add_sub_of_le above,digits_small (by omega) 1 (by omega)] at digit
    have e := l.2.1
    rw [Nat.mul_add,Nat.mul_left_comm _ 2,Nat.mul_comm _ 3] at e
    have high := Nat.mul_le_mul_right k (by omega : 3≤b-1)
    right;omega
  have z := digits_power_bound (by omega : 2≤b) (Nat.lt_of_not_ge above)
  rw [Nat.mul_succ] at z
  have := Nat.le_mul_of_pos_left h (by omega : 0<b-1)
  have := Nat.mul_le_mul_left (b-1) (by omega : 4≤h)
  rw [Nat.mul_comm _ 4] at this
  left;omega
end Room
end Sync

end Classification.General.PreFast
