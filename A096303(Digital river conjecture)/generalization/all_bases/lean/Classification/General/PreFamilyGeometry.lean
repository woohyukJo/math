import Classification.General.PreFamilySupply

/-! Space for four outer words. The inverse-order relation also makes the reverse error small compared with the last subcell. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r Z C A q e F S D T W : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace Sync

def divisor (b : Nat) := 200*b*b
def size (b L : Nat) := (L+1)*(4*b)
def start (b h k q : Nat) := b^k-(q+1)*b^(h+1)

namespace Room
variable (a : Room b h d g C V) (ord : Orders b (centre b h d) V k)
include a ord

theorem deep : 16*(b*(h+2))≤k ∧ h+6≤k := by
  have := a.base
  have := a.error
  have := a.kbig ord
  have := Nat.le_mul_of_pos_left (h+2) (by omega : 0<b)
  omega

theorem height_limit : level b k≤2*b*b^(h+1) ∧ k≤4*b^(h+1) := by
  have := a.base
  have := a.balance ord
  have := a.limits
  have := a.pivot_bounds
  have := Nat.le_mul_of_pos_left V (by omega : 0<b)
  have := Nat.mul_le_mul (Nat.sub_le b 1) (by omega : h≤h+2)
  have := Nat.pow_le_pow_right (by omega : 0<b) (by omega : h≤h+2)
  have th : level b k≤2*b*b^(h+1) := by
    rw [level,Nat.mul_succ,Nat.mul_assoc,← Nat.pow_succ' (n:=h+1),show (h+1).succ=h+2 by rfl]
    have := Nat.le_mul_of_pos_right b (by omega : 0<h+2)
    omega
  refine ⟨th,Nat.le_of_mul_le_mul_left ?_ (by omega : 0<b-1)⟩
  have more := Nat.mul_le_mul_right (b^(h+1)) (by omega : 2*b≤(b-1)*4)
  rw [Nat.mul_assoc (b-1)] at more
  rw [level,Nat.mul_succ] at th;omega

theorem precise : 100*(level b k/divisor b) ≤ b^h := by
  have := a.base
  have upper := (a.height_limit ord).1
  rw [Nat.pow_succ',← Nat.mul_assoc] at upper
  have pay := Nat.le_trans (Nat.div_mul_le_self (level b k) (divisor b)) upper
  have pos : 0<2*b*b := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc,Nat.mul_comm (2*b*b*100)]
  have e : 2*b*b*100=divisor b := by
    rw [divisor,show 200=2*100 by rfl];ac_rfl
  rwa [e]

theorem long : 10*b^(h+1)+1 ≤ b^(k-1) ∧ b^(k-1)≤b^k := by
  have := a.base
  have := a.deep ord
  have w := Nat.pow_le_pow_right (by omega : 0<b) (show h+1+1≤k-1 by omega)
  rw [Nat.pow_succ'] at w
  have := Nat.mul_lt_mul_of_pos_right (by omega : 10<b) (Nat.pow_pos (n:=h+1) (by omega : 0<b))
  exact ⟨by omega,Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)⟩

theorem origin (q4 : q≤3) :
    start b h k q+(q+1)*b^(h+1)=b^k ∧ b^(h+1)∣start b h k q ∧
    b^k+1≤start b h k q+b^(k-1) ∧ start b h k q+b^(h+1)≤b^k := by
  have := a.long ord
  have := a.deep ord
  have l := Nat.le_mul_of_pos_left (b^(h+1)) (by omega : 0<q+1)
  have u := Nat.mul_le_mul_right (b^(h+1)) (show q+1≤4 by omega)
  unfold start
  exact ⟨by omega,Nat.dvd_sub (Nat.pow_dvd_pow b (by omega)) (Nat.dvd_mul_left _ _),
    by omega,by omega⟩

theorem clear : 2*(level b k+level b k/divisor b)+floor b h d k ≤ 2*pivot b h d := by
  have := a.precise ord
  have := a.balance ord
  have := a.base
  have := a.limits
  have := Nat.le_mul_of_pos_left V (by omega : 0<b)
  have := Nat.mul_le_mul (Nat.sub_le b 1) (by omega : h≤h+2)
  have := Nat.le_mul_of_pos_right b (by omega : 0<h+2)
  have eq : level b k=(b-1)*k+(b-1) := Nat.mul_succ _ _
  omega
end Room
end Sync

end Classification.General.PreFast
