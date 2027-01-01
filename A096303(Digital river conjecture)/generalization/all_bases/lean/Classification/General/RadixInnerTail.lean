import Classification.General.RadixInnerStrong

/-! Split the final 2j digits into two blocks of length j. The quadratic estimate costs at most 2/3 on the second block and strictly less than 3/5 on their common displacement. -/
namespace Classification.General.Radix
namespace Inner

open Mass
variable {b n m j k t u q v x y d l a : Nat} {z : Weight}

theorem short (pos : 0<k) (large : 4*k≤9*j) : 3*(k-1)^j≤2*k^j := by
  have sq := Nat.mul_le_mul (by omega : 13*k≤9*(k+j)) (by omega : 13*k≤9*(k+j))
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 9] at sq
  have cost : 3*(k*k)≤quad k j := by unfold quad;omega
  have := Nat.le_trans (Nat.mul_le_mul_right _ cost) (second_order pos j)
  rw [Nat.mul_comm 3,Nat.mul_comm 2,Nat.mul_assoc (k*k) 3,Nat.mul_assoc (k*k) 2] at this
  exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos pos pos)

theorem long (hk : 2≤k) (large : 8*k≤15*t) : 5*(k-1)^t<3*k^t := by
  have pos := Nat.mul_pos (by omega : 0<k) (by omega : 0<k)
  have sq := Nat.mul_le_mul (by omega : 23*k≤15*(k+t)) (by omega : 23*k≤15*(k+t))
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 15] at sq
  have cost : 10*(k*k)<3*quad k t := by unfold quad;omega
  have strong := Nat.mul_lt_mul_of_pos_right cost (Nat.pow_pos (by omega : 0<k-1) (n:=t))
  have weak := Nat.mul_le_mul_left 3 (second_order (by omega : 0<k) t)
  rw [← Nat.mul_assoc,← Nat.mul_assoc 3] at weak
  have both := Nat.lt_of_lt_of_le strong weak
  apply Nat.lt_of_mul_lt_mul_left (a:=2*(k*k))
  calc
    _ = 10*(k*k)*(k-1)^t := by rw [show (10:Nat)=2*5 by decide];ac_rfl
    _ < 3*(2*(k*k))*k^t := both
    _ = _ := by ac_rfl

theorem two_blocks (hk : 2≤k) (size : 4*k≤9*j) (gap : 8*k≤15*t) :
    (k-1)^t*(k^j+(k-1)^j)<k^t*k^j := by
  have left := Nat.mul_le_mul_left ((k-1)^t) (short (by omega : 0<k) size)
  have right := Nat.mul_lt_mul_of_pos_right (long hk gap) (Nat.pow_pos (by omega : 0<k) (n:=j))
  rw [Nat.mul_left_comm ((k-1)^t) 3,Nat.mul_left_comm ((k-1)^t) 2] at left
  rw [Nat.mul_assoc,Nat.mul_assoc 3] at right
  rw [Nat.mul_add];omega

theorem tail (hk : 2≤k) (pos : 0<j) (size : 4*k≤9*j)
    (split : b=d+(j+j)) (gap : 8*k≤15*(d-a)) :
    k^a*(geom (heavy k) b-before (heavy k) b d)<(k-1)^a*before (heavy k) b j := by
  let z := heavy k
  have hz : z.Valid := heavy_valid hk
  have sum : geom z b-before z b d=(k-1)^d*(geom z j*(k^j+(k-1)^j)) := by
    rw [before,split,Nat.add_sub_cancel_left,PreNarrow.join hz d,Nat.add_sub_cancel_left,
      PreNarrow.join hz j]
    change _ = z.n^d*(geom z j*(z.q^j+z.n^j))
    rw [Nat.mul_add (geom z j),Nat.mul_comm (geom z j) (z.n^j)]
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le (by omega : a≤d)
  have sep := two_blocks hk size (by omega : 8*k≤15*t)
  have factor := Nat.mul_pos (Nat.pow_pos (by omega : 0<k) (n:=a))
    (Nat.mul_pos (Nat.pow_pos (by omega : 0<k-1) (n:=a)) (geom_pos hz pos))
  rw [sum,before,show b-j=d+j by omega]
  change _ < (k-1)^a*(geom z j*k^(d+j))
  rw [eq,Nat.pow_add (k-1) a t,Nat.pow_add k (a+t) j,Nat.pow_add k a t]
  calc
    _ = k^a*((k-1)^a*geom z j)*((k-1)^t*(k^j+(k-1)^j)) := by ac_rfl
    _ < k^a*((k-1)^a*geom z j)*(k^t*k^j) := Nat.mul_lt_mul_of_pos_left sep factor
    _ = _ := by ac_rfl
end Inner

end Classification.General.Radix
