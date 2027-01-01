import Classification.General.RadixInnerPower

/-! For k=floor(4b/25), the ratio (k-1)/k is calibrated at the two line exponents. The normalized sum of its digit weights is at least 35. -/
namespace Classification.General.Radix
namespace Inner

open Mass
variable {b n m j k t u q v x y d l a : Nat} {z : Weight}

def den (b : Nat) := 4*b/25
def heavy (k : Nat) : Weight := ⟨k-1,k⟩

theorem decay (hk : 2≤k) (le : v*(k-1)≤k-1+t) : v*(k-1)^t≤k^t := by
  have main := first_order (k-1) t
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at main
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<k-1)
  rw [← Nat.mul_assoc,Nat.mul_comm (k-1) v]
  exact Nat.le_trans (Nat.mul_le_mul_right _ le) main

theorem cheap (hk : 2≤k) (le : 3*t≤k) : 2*k^t≤3*(k-1)^t := by
  have loss := power_difference (n:=k-1) (q:=k) (by omega) t
  have total := Nat.mul_le_mul_right (k^t) le
  rw [Nat.mul_assoc,Nat.mul_comm k] at total
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<k)
  rw [Nat.mul_assoc,Nat.mul_assoc];omega

theorem slower (hk : 16≤k) (le : 3*t≤10*k) : k^t≤35*(k-1)^t := by
  have low := strong_floor hk
  have full : k^(k*3+k/3)≤35*(k-1)^(k*3+k/3) := by
    have x := Nat.pow_le_pow_left low 3
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at x
    have total := Nat.mul_le_mul x (cheap (by omega : 2≤k) (Nat.mul_div_le k 3))
    rw [Nat.pow_add,Nat.pow_add]
    rw [Nat.mul_mul_mul_comm (7^3) (k^(k*3)) 2,
      Nat.mul_mul_mul_comm (20^3) ((k-1)^(k*3)) 3] at total
    omega
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le (by omega : t≤k*3+k/3)
  rw [eq,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc] at full
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_trans full (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le k 1) _)))
    (Nat.pow_pos (by omega))

theorem heavy_valid (hk : 2≤k) : (heavy k).Valid := by
  change 0<k-1 ∧ k-1<k;omega

theorem heavy_mass (hk : 41≤k) (le : 6*k≤b) :
    35*k^(b-1)≤geom (heavy k) b := by
  have small := decay (by omega : 2≤k) (by omega : 7*(k-1)≤k-1+b)
  have eq : geom (heavy k) b=k^b-(k-1)^b := by
    unfold geom heavy
    dsimp only
    rw [show k-(k-1)=1 by omega,Nat.div_one]
  have high := Nat.mul_le_mul_right (k^(b-1)) hk
  rw [← Nat.pow_succ',show (b-1).succ=b by omega] at high
  omega

theorem heavy_cal (hb : 257≤b) : PreInner.Calibrated b (heavy (den b)) := by
  let k := den b
  have hk : 41≤k := by unfold k den;omega
  have upper : 6*k≤b := by unfold k den;omega
  have valid := heavy_valid (by omega : 2≤k)
  refine ⟨valid,?_,?_⟩
  · have slow : 3*PreInner.slow b≤10*k := by unfold k den PreInner.slow;omega
    have floor := slower (by omega : 16≤k) slow
    have div := heavy_mass hk upper
    exact Nat.le_trans (Nat.mul_le_mul_left (k^(b-1)) floor)
      (by rw [← Nat.mul_assoc,Nat.mul_comm _ 35];exact Nat.mul_le_mul_right _ div)
  have top := PreNarrow.cap valid (by omega : 1≤b)
  have size := Nat.mul_le_mul_left b (by omega : 6*(k-1)≤b)
  rw [Nat.mul_left_comm b 6,← Nat.pow_two] at size
  have bound := decay (by omega : 2≤k)
    (by unfold PreInner.fast;omega : b*(k-1)≤k-1+PreInner.fast b)
  exact Nat.le_trans (Nat.mul_le_mul_right _ top)
    (by rw [Nat.mul_comm b, Nat.mul_assoc];exact Nat.mul_le_mul_left _ bound)
end Inner

end Classification.General.Radix
