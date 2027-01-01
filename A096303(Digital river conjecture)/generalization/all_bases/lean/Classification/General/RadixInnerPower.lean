import Classification.General.PreInnerFinite
import Classification.General.PreObserveWeight

/-! Rational bounds for the strong weight. The estimates are valid at arbitrary exponents and require only integer arithmetic. -/
namespace Classification.General.Radix
namespace Inner

open Mass
variable {b n m j k t u q v x y d l a : Nat} {z : Weight}

theorem first_order (k t : Nat) : (k+t)*k^t≤k*(k+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have rise : (k+t+1)*k≤(k+t)*(k+1) := by rw [Nat.succ_mul,Nat.mul_succ];omega
    calc
      _ = (k+t+1)*k*k^t := by rw [Nat.pow_succ',Nat.mul_assoc,Nat.add_succ]
      _ ≤ (k+t)*(k+1)*k^t := Nat.mul_le_mul_right _ rise
      _ = (k+t)*k^t*(k+1) := by ac_rfl
      _ ≤ k*(k+1)^t*(k+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.mul_assoc,← Nat.pow_succ]

theorem mono (large : 2≤k) :
    (k-1)^k*(k+1)^(k+1)≤k^k*k^(k+1) := by
  let x := (k-1)*(k+1)
  have eq : x+1=k*k := by
    unfold x
    rw [Nat.mul_succ,Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left k (by omega : 0<k)
    omega
  have pos : 0<x := Nat.mul_pos (by omega : 0<k-1) (Nat.succ_pos k)
  have key : (k+1)*x≤k*(x+k) := by
    rw [Nat.succ_mul,Nat.mul_add];omega
  rw [Nat.pow_succ (k+1),← Nat.mul_assoc,← Nat.mul_pow,
    Nat.pow_succ k,← Nat.mul_assoc,← Nat.mul_pow]
  change x^k*(k+1)≤(k*k)^k*k
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = x^k*((k+1)*x) := by ac_rfl
    _ ≤ x^k*(k*(x+k)) := Nat.mul_le_mul_left _ key
    _ = (x+k)*x^k*k := by ac_rfl
    _ ≤ x*(x+1)^k*k := Nat.mul_le_mul_right _ (first_order x k)
    _ = _ := by rw [eq];ac_rfl

theorem strong_floor (lo : 16≤k) : 7*k^k≤20*(k-1)^k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  clear lo
  induction d with
  | zero => decide
  | succ d ih =>
    let m := 16+d
    have up := mono (by unfold m;omega : 2≤m)
    have pos := Nat.pow_pos (n:=m) (by unfold m;omega : 0<m)
    rw [show 16+d.succ=m+1 by rfl,Nat.add_sub_cancel]
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = 7*m^m*(m+1)^(m+1) := by ac_rfl
      _ ≤ 20*(m-1)^m*(m+1)^(m+1) := Nat.mul_le_mul_right _ ih
      _ = 20*((m-1)^m*(m+1)^(m+1)) := Nat.mul_assoc _ _ _
      _ ≤ 20*(m^m*m^(m+1)) := Nat.mul_le_mul_left _ up
      _ = _ := by ac_rfl

def quad (k t : Nat) := k*k+(k+t)*(k+t)

theorem quad_step (k t : Nat) :
    quad (k+1) (t+1)*k≤quad (k+1) t*(k+1) := by
  simp only [quad,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
    Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
  omega

theorem second_order (pos : 0<k) (t : Nat) :
    quad k t*(k-1)^t≤2*(k*k)*k^t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [Nat.succ_sub_one]
  induction t with
  | zero => simp [quad,Nat.two_mul]
  | succ t ih =>
    calc
      _ = quad (k+1) (t+1)*k*k^t := by rw [Nat.pow_succ',Nat.mul_assoc]
      _ ≤ quad (k+1) t*(k+1)*k^t := Nat.mul_le_mul_right _ (quad_step k t)
      _ = quad (k+1) t*k^t*(k+1) := by ac_rfl
      _ ≤ 2*((k+1)*(k+1))*(k+1)^t*(k+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.mul_assoc,← Nat.pow_succ]
end Inner

end Classification.General.Radix
