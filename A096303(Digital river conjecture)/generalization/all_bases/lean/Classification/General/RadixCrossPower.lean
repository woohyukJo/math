import Classification.General.RadixCrossInputs

/-! One normalized comparison of two integer powers implies the required strict mass inequality, uniformly for every nonnegative unit-price offset. -/
namespace Classification.General.Radix
namespace Crossing
open Mass

variable {z : Weight} {b d v n k x y s t j i p m W M U q R : Nat}

theorem strict_of_powers (hz : z.Valid) (dv : d≤b) (vt : v≤b)
    (tail : 100000*z.n^b≤z.q^b)
    (gap : 100000*z.q^b<100000*scaled z b v+99999*scaled z b d) (m : Nat) :
    Timing.Strict b z (signedRate z d m) v 0 := by
  let e := z.q-z.n
  have pos : 0<e := Nat.sub_pos_of_lt hz.2
  have start : before z b v*e=z.q^b-scaled z b v := before_telescope hz vt
  have exactSum : geom z b*e=z.q^b-z.n^b := by
    rw [geom_eq_sum hz]
    have := geom_identity hz b
    unfold e;omega
  have sum : 99999*z.q^b≤100000*(geom z b*e) := by omega
  have order : scaled z b v≤z.q^b := by
    have := Nat.mul_le_mul_right (z.q^(b-v)) (Nat.pow_le_pow_left (Nat.le_of_lt hz.2) v)
    rwa [← Nat.pow_add,Nat.add_sub_of_le vt] at this
  have low : 100000*(before z b v*e)<99999*scaled z b d := by omega
  have eq : z.q^d*scaled z b d=z.n^d*z.q^b := by
    rw [scaled,Nat.mul_left_comm,← Nat.pow_add,Nat.add_sub_of_le dv]
  have bound : z.q^d*before z b v<z.n^d*geom z b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=100000*e)
    calc
      _ = z.q^d*(100000*(before z b v*e)) := by ac_rfl
      _ < z.q^d*(99999*scaled z b d) := Nat.mul_lt_mul_of_pos_left low (Nat.pow_pos hz.qpos)
      _ = z.n^d*(99999*z.q^b) := by rw [Nat.mul_left_comm,eq,Nat.mul_left_comm (z.n^d)]
      _ ≤ z.n^d*(100000*(geom z b*e)) := Nat.mul_le_mul_left _ sum
      _ = _ := by ac_rfl
  rw [Timing.Strict,before_zero,Nat.mul_zero,Nat.add_zero]
  change z.q^d*z.n^m*before z b v<z.n^d*z.q^m*geom z b
  rw [Nat.mul_right_comm,Nat.mul_right_comm (z.n^d)]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right bound (Nat.pow_pos hz.1))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hz.2) _))

theorem decay (hk : 2≤k) (large : 12*k≤b) : 100000*(k-1)^b≤k^b := by
  have low := Nat.pow_le_pow_left (OrderedCharge.exponential_lower (by omega : 0<k)) 12
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm k 12] at low
  have starts : 100000*(k-1)^(12*k)≤k^(12*k) := by
    have := Nat.mul_le_mul_right ((k-1)^(12*k)) (by decide : 100000*60^12≤163^12)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<60^12)
    rw [← Nat.mul_assoc,Nat.mul_comm (60^12)]
    exact Nat.le_trans this low
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le large
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul starts (Nat.pow_le_pow_left (Nat.sub_le k 1) _)

theorem calibrated (hk : 41≤k) (large : 12*k≤b) (small : m≤k)
    (pay : k*(k-1)^p≤k^p) : Timing.WeightBounds b (Inner.heavy k) m p := by
  have hz := Inner.heavy_valid (by omega : 2≤k)
  refine ⟨hz,?_,?_⟩
  · have gain := Inner.slower (by omega : 16≤k) (by omega : 3*m≤10*k)
    have high := Inner.heavy_mass hk (by omega : 6*k≤b)
    exact Nat.le_trans (Nat.mul_le_mul_left (k^(b-1)) gain)
      (by rw [← Nat.mul_assoc,Nat.mul_comm _ 35];exact Nat.mul_le_mul_right _ high)
  have eq : geom (Inner.heavy k) b=k^b-(k-1)^b := by
    unfold geom Inner.heavy
    dsimp only
    rw [show k-(k-1)=1 by omega,Nat.div_one]
  have upper : geom (Inner.heavy k) b≤k^(b-1)*k := by
    rw [← Nat.pow_succ,show (b-1).succ=b by omega,eq];exact Nat.sub_le _ _
  exact Nat.le_trans (Nat.mul_le_mul_right ((k-1)^p) upper)
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ pay)
end Crossing

end Classification.General.Radix
