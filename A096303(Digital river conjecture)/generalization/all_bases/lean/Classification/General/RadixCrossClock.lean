import Classification.General.RadixCrossCut

/-! An index records the first two clock digits at a chosen input. Consecutive indices in one leading cell permit a second comparison at the smaller scale. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N a d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

def tick (b k t : Nat) := t/b^k

theorem times (hb : 2≤b) (t k : Nat) :
    tick b k t*b^k≤t ∧ t<(tick b k t+1)*b^k :=
  ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mp
    (Nat.lt_succ_self _)⟩

theorem large_digit (hb : 2≤b) (low : t<u*b^(k+1)) : tick b k t/b<u := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0<b))).mpr
  rwa [Nat.mul_assoc,← Nat.pow_succ']

theorem clock_width (hb : 2≤b) (time : t<b^(k+2)) : tick b k t<b*b := by
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0<b))).mpr
  rwa [← Nat.pow_two,← Nat.pow_add,Nat.add_comm 2]

theorem leading (hb : 2≤b) (less : j<b*b) : j/b<b :=
  (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr less

theorem offset_tick (b k j : Nat) : offset b k (j/b) (j%b)=j*b^k := by
  rw [offset_eq,Nat.mul_comm (j/b),Nat.div_add_mod]

theorem boundary (hb : 2≤b) (j k : Nat) :
    (j+1)*b^k≤(j/b+1)*b^(k+1) := by
  have low : j<(j/b+1)*b := (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mp (Nat.lt_succ_self _)
  rw [Nat.pow_succ',← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ low

theorem time_order (hb : 2≤b) (le : l≤t) : tick b k l≤tick b k t := by
  have hi := (times hb l k).1
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (Nat.le_trans hi le)

theorem next_tick (hb : 2≤b) (k j : Nat) : tick b k (j*b^k)=j := by
  rw [tick,Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]

theorem width_of_pair (hb : 2≤b) (le : j≤n) (same : j/b=n/b)
    (left : j*b^k≤t) (right : t<(n+1)*b^k) :
    t-j*b^k<(n%b-j%b+1)*b^k ∧ t-j*b^k≤b^(k+1) := by
  have wide := Nat.mod_lt n (by omega : 0<b)
  have a := Nat.div_add_mod n b
  have c := Nat.div_add_mod j b
  rw [same] at c
  have eq : n+1=(n%b-j%b+1)+j := by omega
  have room := Nat.mul_le_mul_right (b^k) (by omega : n%b-j%b+1≤b)
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at room
  rw [eq,Nat.add_mul] at right
  exact ⟨by omega,by omega⟩
end Crossing

end Classification.General.Radix
