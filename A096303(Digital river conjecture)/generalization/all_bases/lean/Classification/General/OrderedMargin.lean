import Classification.General.OrderedLoss
import Classification.General.OrderedGrowth

/-! A uniform strict margin for OrderedCharge §2. The estimate uses
    only integer arithmetic at the single weight (b−1)/b. -/
namespace Classification.General.OrderedCharge

open Mass

variable {b n A G T C j : Nat}

theorem weight_total (hb : 2 ≤ b) :
    geom (weight b) b + (b-1)^b = b*b^(b-1) := by
  have sub : b-(b-1) = 1 := by omega
  have le := Nat.pow_le_pow_left (Nat.sub_le b 1) b
  change (b^b-(b-1)^b)/(b-(b-1)) + _ = _
  rw [sub, Nat.div_one, Nat.sub_add_cancel le, ← Nat.pow_succ',
    show (b-1).succ = b by omega]

theorem heavy (hb : 11 ≤ b) :
    b*b^(b-1) < 2*(geom (weight b) b-b^(b-1)) := by
  have hb' : 2 ≤ b := by omega
  have ratio := exponential_lower (by omega : 0 < b)
  have top : b^b = b*b^(b-1) := by
    rw [← Nat.pow_succ', show (b-1).succ = b by omega]
  rw [top] at ratio
  have pos : 0 < b^(b-1) := Nat.pow_pos (by omega)
  have mul := Nat.mul_le_mul_right (b^(b-1)) hb
  have := weight_total hb'
  omega

theorem first_margin (hb : 2 ≤ b) : b * rebate (weight b) b 1 < geom (weight b) b := by
  let D := b-1
  have dp : 0 < D := by unfold D; omega
  have eq : rebate (weight b) b 1 + D^(D-1)*b = b^D := by
    have le := scaled_antitone (valid hb) (Nat.zero_le _) (Nat.sub_le D 1)
    simp only [scaled, weight, Nat.pow_zero, Nat.one_mul, Nat.sub_zero,
      show D-(D-1) = 1 by omega, Nat.pow_one] at le
    rw [rebate, Nat.pow_one, Nat.mul_one, scaled, show b-1 = D from rfl,
      show D-(D-1) = 1 by omega, Nat.pow_one]
    exact Nat.sub_add_cancel le
  have sq := Nat.pow_lt_pow_left (by unfold D; omega : D < b) (by decide : 2 ≠ 0)
  have fee : D^b < b*(D^(D-1)*b) := by
    have h := Nat.mul_lt_mul_of_pos_right sq (Nat.pow_pos dp (n := D-1))
    rw [← Nat.pow_add, show 2+(D-1) = b by unfold D; omega, Nat.pow_two] at h
    rw [← Nat.mul_assoc, Nat.mul_right_comm b]
    exact h
  have total : geom (weight b) b + D^b = b*b^D := weight_total hb
  have sum := Nat.mul_le_mul_left b (Nat.le_of_eq eq)
  rw [Nat.mul_add] at sum
  omega

def errorNum (b A : Nat) := A*b + 4*(A+1)

/-- r^j ≤ 1−E, with both denominators cleared. -/
def Threshold (b A j : Nat) :=
  b^2*(b-1)^j + errorNum b A*b^j ≤ b^2*b^j

theorem loss_margin (pos : 0 < A) (hb : 0 < b)
    (first : b*C < G) (tail : b*T < 2*(G-T)) :
    b^2 * lossNum G T A C < errorNum b A * lossDen G T := by
  have hd : 0 < G-T := by omega
  have a : b^2 * (A*C*(G-T)^2) < A*b*lossDen G T := by
    calc
      _ = A*b*(G-T)^2 * (b*C) := by rw [Nat.pow_two b]; ac_rfl
      _ < A*b*(G-T)^2 * G :=
        Nat.mul_lt_mul_of_pos_left first (Nat.mul_pos (Nat.mul_pos pos hb) (Nat.pow_pos hd))
      _ = _ := by unfold lossDen; ac_rfl
  have cap : (A+1)*(G-T)+T ≤ (A+1)*G := by
    have low : T ≤ (A+1)*T := Nat.le_mul_of_pos_left T (Nat.succ_pos A)
    have hi := Nat.mul_le_mul_left (A+1) (by omega : T ≤ G)
    rw [Nat.mul_sub]
    omega
  have c : b^2 * (((A+1)*(G-T)+T)*T^2) ≤ 4*(A+1)*lossDen G T := by
    calc
      _ = ((A+1)*(G-T)+T)*(b*T)^2 := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ (A+1)*G*(2*(G-T))^2 :=
        Nat.mul_le_mul cap (Nat.pow_le_pow_left (Nat.le_of_lt tail) _)
      _ = _ := by
        rw [Nat.mul_pow, show 2^2 = 4 by decide, lossDen]
        ac_rfl
  rw [lossNum, Nat.mul_add (b^2), errorNum, Nat.add_mul (A*b)]
  exact Nat.add_lt_add_of_lt_of_le a c

private theorem combine_margin {N D : Nat} (bound : Threshold b A j)
    (gap : b^2*N < errorNum b A*D) (hb : 0 < b) :
    D*(b-1)^j + b^j*N < D*b^j := by
  have strict := Nat.mul_lt_mul_of_pos_right gap (Nat.pow_pos hb (n := j))
  apply Nat.lt_of_mul_lt_mul_left (a := b^2)
  calc
    _ = b^2*(b-1)^j*D + b^2*N*b^j := by rw [Nat.mul_add]; ac_rfl
    _ < b^2*(b-1)^j*D + errorNum b A*D*b^j := Nat.add_lt_add_left strict _
    _ = (b^2*(b-1)^j + errorNum b A*b^j)*D := by rw [Nat.add_mul]; ac_rfl
    _ ≤ b^2*b^j*D := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl

private theorem retained {D N total lost keep X Y : Nat}
    (gap : D*X+Y*N < D*Y) (sum : keep+lost = total) (lossCap : D*lost ≤ N*total) :
    D*X*total + total ≤ D*Y*keep := by
  have cut := Nat.mul_le_mul_right total gap
  rw [Nat.succ_mul, Nat.add_mul] at cut
  have extra : D*Y*lost ≤ Y*N*total := by
    calc
      _ = Y*(D*lost) := by ac_rfl
      _ ≤ Y*(N*total) := Nat.mul_le_mul_left _ lossCap
      _ = _ := by ac_rfl
  have full : D*Y*total = D*Y*keep + D*Y*lost := by rw [← sum, Nat.mul_add]
  omega

def reserve (b : Nat) := lossDen (geom (weight b) b) (b^(b-1))

/-- Exact positive slack 1/reserve after multiplying the spatial
    mass by b^j. The same denominator works at every grid depth n. -/
theorem retained_mass (hb : 11 ≤ b) (pos : 0 < A) (bound : Threshold b A j) (n : Nat) :
    let z := weight b
    reserve b*(b-1)^j*(geom z b)^n + (geom z b)^n ≤
      reserve b*b^j*kept z b A n := by
  have hb2 : 2 ≤ b := by omega
  have bp : 0 < b := by omega
  have tail := heavy hb
  have gap := loss_margin pos bp (first_margin hb2) tail
  have small : b^(b-1) ≤ geom (weight b) b := by omega
  exact retained (combine_margin bound gap bp) (mass_partition hb2 (valid hb2) A n)
    (loss_bound hb2 (valid hb2) small A n)

end Classification.General.OrderedCharge
