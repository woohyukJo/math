import Classification.General.ReverseCeiling
import Classification.General.LevelCrossing

/-! Reverse deficits for the speed-b barrier. The same pivot works
for the two choices of margin in SpeedB and FiveSteps. -/

namespace Classification.General.Reverse

variable {b k H c lo hi : Nat} {a : Int} {x : Nat → Nat}

/-- Choose a multiple of the leading place, rounding to the next power
when more than half of a digit would be required. -/
theorem half_pivot (hb : 3 ≤ b) (pos : 0 < H) :
    ∃ p Y, b^p ≤ H ∧ H ≤ Y ∧ Y ≤ 2*H ∧ Y ≤ b^(p+1) ∧ digits b Y ≤ (b+1)/2 := by
  have hb2 : 2 ≤ b := by omega
  obtain ⟨p,_,low,top⟩ := scaled_power_window hb2 Nat.zero_lt_one (by
    simpa using pos : 1*b^0 ≤ H)
  rw [Nat.one_mul] at low top
  let V := b^p
  have pv : 0 < V := Nat.pow_pos (by omega)
  have up : H < b*V := by rw [Nat.pow_succ'] at top; exact top
  have first := Nat.div_mul_le_self H V
  have last : H < (H/V+1)*V :=
    (Nat.div_lt_iff_lt_mul pv).mp (Nat.lt_succ_self _)
  by_cases small : H/V+1 ≤ (b+1)/2
  · have less : H/V+1 < b := by omega
    refine ⟨p,(H/V+1)*V,low,Nat.le_of_lt last,?_,?_,?_⟩
    · rw [Nat.succ_mul]
      change V ≤ H at low
      omega
    · rw [Nat.pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt less)
    · unfold V
      rw [digits_shift hb2,digits_small hb2 _ less]
      exact small
  have floor := Nat.mul_le_mul_right V (show b ≤ 2*(H/V) by omega)
  rw [Nat.mul_assoc] at floor
  refine ⟨p,b^(p+1),low,Nat.le_of_lt top,?_,Nat.le_refl _,?_⟩
  · rw [Nat.pow_succ']
    change b*V ≤ 2*H
    omega
  · have one := digits_shift hb2 1 (p+1)
    rw [Nat.one_mul,digits_small hb2 1 (by omega)] at one
    omega

/-- The excess can be paid for from 4D through four digits, and
from a quarter of the leading place thereafter. -/
theorem excess_room {p : Nat} (hb : 11 ≤ b) (large : 4 ≤ p) :
    4*(3*b*((b-1)*(p+1))) ≤ b^p := by
  have cap := power_affine (by omega : 2 ≤ b) (k:=2) (a:=12) (c:=36)
    (by decide) (Nat.le_trans (by decide : 12*2+36 ≤ 11^2) (Nat.pow_le_pow_left hb _))
    (show 2 ≤ p-2 by omega)
  calc
    _ = b*(b-1)*(12*(p+1)) := by rw [show 12=4*3 by decide]; ac_rfl
    _ ≤ b^2*b^(p-2) := Nat.mul_le_mul (by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (by omega))
      (by omega)
    _ = b^p := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 2 ≤ p)]

theorem rounded_bound (hb : 11 ≤ b) (hh : 0 < H) (hc : (b+1)/2 ≤ c)
    (ha : a ≤ -(↑(b-1 : Nat) : Int) - ↑c) :
    Bounded b a H (2*H+max (4*(b-1)) (H/4)+1) := by
  intro lo hi x ord seg init
  obtain ⟨p,Y,low,cover,top,width,cost⟩ := half_pivot (by omega : 3 ≤ b) hh
  let F := (b-1)*(p+1)
  have hb2 : 2 ≤ b := by omega
  have reduced := seg.shift (Nat.le_trans cover (Nat.le_add_right Y F))
    (fun u hu => by
      have := digits_power_bound hb2 (Nat.lt_of_lt_of_le hu width)
      unfold F
      omega)
    (digits_add_le b Y)
  have cheap : a+digits b Y ≤ -(↑(b-1 : Nat) : Int) := by omega
  have start : x hi-Y ≤ F := by omega
  by_cases small : p < 4
  · have seed := row_ceiling (p:=4) (c:=0) hb2 (by omega) (by omega)
    have le : F ≤ (b-1)*4 := Nat.mul_le_mul_left _ small
    have bound := seed.bounds le (d:=a+digits b Y) (by omega)
      (Nat.lt_succ_self _) ord reduced start
    omega
  have pos : 1 ≤ F := Nat.mul_pos (show 0 < b-1 by omega) (Nat.succ_pos p)
  have tighter : a + digits b Y ≤ -(ceilingCost b : Int) := by unfold ceilingCost; omega
  have bound := half_ceiling hb pos ord (reduced.weaken tighter (Nat.le_refl _)) start
  unfold F at bound
  have := excess_room hb (by omega : 4 ≤ p)
  omega

/-- For the smaller carry orders the original floor is enough. The
correction for the last complete row requires 2*k ≤ b+c+3. -/
def carryCap (b k : Nat) :=
  let K := (b-1)*k
  if k ≤ 11 then K else 2*K+max (4*(b-1)) (K/4)

def margin (b : Nat) := min (b-2) ((b+1)/2+8)

theorem carry_bound (hb : 11 ≤ b) (hk : 6 ≤ k) (hc : margin b ≤ c) :
    Bounded b (-(↑(b-1 : Nat) : Int)-↑c) ((b-1)*k) (carryCap b k+1) := by
  intro lo hi x order seg init
  unfold margin at hc
  unfold carryCap
  dsimp only
  split
  · rename_i h
    exact (row_ceiling (p:=k) (c:=c) (by omega : 2 ≤ b) (by omega) (by omega)).bounds
      (Nat.le_refl _) (by omega) (Nat.lt_succ_self _) order seg init
  exact rounded_bound hb (Nat.mul_pos (by omega) (by omega)) (by omega : (b+1)/2 ≤ c)
    (Int.le_refl _) order seg init

theorem carry_size (hb : 11 ≤ b) (hk : 6 ≤ k) : carryCap b k < b^k := by
  have h := power_affine (by omega : 2 ≤ b) (k:=5) (a:=3) (c:=3) (by decide)
    (Nat.le_trans (by decide : 3*5+3 ≤ 11^5) (Nat.pow_le_pow_left hb _))
    (show 5 ≤ k-1 by omega)
  have le := Nat.mul_le_mul_left (b-1) hk
  calc
    _ ≤ 3*((b-1)*k) := by unfold carryCap; dsimp only; split <;> omega
    _ = (b-1)*(3*k) := by rw [Nat.mul_left_comm]
    _ < b*(3*k) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ b*b^(k-1) := Nat.mul_le_mul_left _ (by omega)
    _ = b^k := by rw [← Nat.pow_succ',show (k-1).succ=k by omega]

theorem recovery_digits (hb : 11 ≤ b) (hk : 12 ≤ k)
    {v : Nat} (bound : v ≤ carryCap b k) : 4*digits b v ≤ (b-1)*k := by
  have h := power_affine (by omega : 2 ≤ b) (k:=2) (a:=12) (c:=21) (by decide)
    (Nat.le_trans (by decide : 12*2+21 ≤ 11^2) (Nat.pow_le_pow_left hb _))
    (show 2 ≤ k/4-1 by omega)
  have le := Nat.mul_le_mul_left (b-1) hk
  have size : v < b^(k/4) := by
    calc
      _ ≤ 3*((b-1)*k) := by unfold carryCap at bound; dsimp only at bound; split at bound <;> omega
      _ = (b-1)*(3*k) := by rw [Nat.mul_left_comm]
      _ < b*(3*k) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ b*b^(k/4-1) := Nat.mul_le_mul_left _ (by omega)
      _ = b^(k/4) := by rw [← Nat.pow_succ',show (k/4-1).succ=k/4 by omega]
  have low := digits_power_bound (by omega : 2 ≤ b) size
  have top := Nat.mul_le_mul_left (b-1) (by omega : 4*(k/4) ≤ k)
  rw [Nat.mul_left_comm] at top
  omega

/-- Three recovery steps suffice for both values of the coefficient
margin. No estimate of the frequency of large carries is required. -/
theorem recovery_charge (hb : 11 ≤ b) (hk : 6 ≤ k) (hc : margin b ≤ c)
    {v : Nat} (bound : v ≤ carryCap b k) :
    carryCap b k + 3*(digits b v+3) < 3*((b-1)*k+c) := by
  unfold margin at hc
  by_cases small : k ≤ 11
  · have eq : carryCap b k = (b-1)*k := if_pos small
    have width : v < b^2 := by
      rw [Nat.pow_two]
      exact Nat.lt_of_le_of_lt (by rwa [← eq] : v ≤ (b-1)*k)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : k ≤ b))
          (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)))
    have cost := digits_power_bound (by omega : 2 ≤ b) width
    have := Nat.mul_le_mul_left (b-1) hk
    omega
  have cost := recovery_digits hb (by omega) bound
  have := Nat.mul_le_mul_left (b-1) (by omega : 12 ≤ k)
  have eq : carryCap b k = 2*((b-1)*k)+max (4*(b-1)) ((b-1)*k/4) := if_neg small
  omega

end Classification.General.Reverse
