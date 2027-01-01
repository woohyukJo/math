import Classification.General.PreHighPivot

/-! A uniform bound of 9K/5 for long carries, with K=(b-1)k.
The digit charge on this range is at most K/12. For short carries
the reverse map can only decrease the initial deficit. -/
namespace Classification.General.PreHigh

open Reverse

variable {b k a v : Nat}

def cap (b k : Nat) := 9*((b-1)*k)/5

theorem large_order (hb : 128 ≤ b) (hk : b/4 < k) :
    33 ≤ k ∧ 33*(b-1) ≤ (b-1)*k := by
  have low : 33 ≤ k := by omega
  exact ⟨low,by rw [Nat.mul_comm 33]; exact Nat.mul_le_mul_left _ low⟩

theorem bounded (hb : 128 ≤ b) (hk : b/4 < k) (price : b-1+12 ≤ 4*a) :
    Bounded b (-(↑(b-1 : Nat):Int)-a) ((b-1)*k) (cap b k+1) := by
  intro lo hi x le seg init
  have base : 2 ≤ b := by omega
  have enough := (large_order hb hk).2
  obtain ⟨p,Y,low,start,top,width,cost⟩ := rounded hb (by omega : b ≤ (b-1)*k)
  let F := (b-1)*(p+1)
  have shifted := seg.shift (Nat.le_trans start (Nat.le_add_right Y F))
    (fun z h => by
      have := digits_power_bound base (Nat.lt_of_lt_of_le h width)
      unfold F
      omega)
    (digits_add_le b Y)
  have small : x hi-Y ≤ F := by omega
  unfold cap
  by_cases short : p < 4
  · have fit : F ≤ 4*b+b/2 := by
      have := Nat.mul_le_mul_left (b-1) (by omega : p+1 ≤ 4)
      exact Nat.le_trans this (by omega)
    have cheap : -(↑(b-1 : Nat):Int)-a+digits b Y ≤ -↑(b/2+4 : Nat) := by omega
    have bound := (ceiling4 hb).bounds fit cheap (Nat.lt_succ_self _) le shifted small
    omega
  have positive : 1 ≤ F := Nat.mul_pos (by omega : 0 < b-1) (Nat.succ_pos p)
  have cheap : -(↑(b-1 : Nat):Int)-a+digits b Y ≤ -(ceilingCost b : Int) := by
    unfold ceilingCost
    omega
  have bound := half_ceiling (by omega) positive le
    (shifted.weaken cheap (Nat.le_refl _)) small
  have left : 4*(3*b*F) ≤ b^p := excess_room (by omega) (by omega)
  omega

theorem cap_room (hb : 128 ≤ b) (hk : 3 ≤ k) : cap b k < b^k := by
  have pos : 2 ≤ b := by omega
  have up := power_affine pos (a:=2) (c:=2) (k:=1) (by decide)
    (by rw [Nat.pow_one]; omega) (by omega : 1 ≤ k-1)
  have lt := Nat.mul_lt_mul_of_pos_right (by omega : b-1 < b) (by omega : 0 < k)
  have bound := Nat.mul_le_mul_left b up
  rw [← Nat.pow_succ',show (k-1).succ=k by omega,
    show 2*(k-1)+2=2*k by omega,Nat.mul_left_comm b 2] at bound
  unfold cap
  omega

theorem long_charge (hb : 128 ≤ b) (hk : b/4 < k) (fit : v ≤ cap b k) :
    12*digits b v ≤ (b-1)*k := by
  let q := k/12
  have large := (large_order hb hk).1
  have deep : 2 ≤ q := by unfold q; omega
  have exp : 2*k ≤ b^(q-1) := by
    have positive := pow_grows (by omega : 2 ≤ b) (q-2)
    have high := Nat.mul_le_mul_right (b^(q-2)) hb
    rw [← Nat.pow_succ',show (q-2).succ=q-1 by omega] at high
    unfold q at *
    omega
  have lt := Nat.mul_lt_mul_of_pos_right (by omega : b-1 < b) (by omega : 0 < k)
  have top := Nat.mul_le_mul_left b exp
  rw [← Nat.pow_succ',show (q-1).succ=q by omega,Nat.mul_left_comm b 2] at top
  have short := digits_power_bound (by omega : 2 ≤ b)
    (by unfold cap at fit; omega : v < b^q)
  have more := Nat.mul_le_mul_left (b-1) (by unfold q; omega : 12*q ≤ k)
  rw [Nat.mul_left_comm] at more
  omega

theorem short_charge (hb : 128 ≤ b) (hk : k ≤ b/4) (price : b-1+12 ≤ 4*a)
    (small : v < (b-1)*k) : digits b v ≤ b-1+a := by
  have low := Nat.mul_le_mul_right k (Nat.sub_le b 1)
  have upper := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
    (by rw [Nat.mul_comm]; omega : v < k*b)
  have rem := Nat.mod_lt v (by omega : 0 < b)
  rw [digits_eq (by omega : 2 ≤ b),digits_small (by omega) _ (by omega : v/b < b)]
  omega

end Classification.General.PreHigh
