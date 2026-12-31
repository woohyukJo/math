import Classification.General.UnitTravel

/-! Uniform rational bounds for the start mass, extra clock cell and
retained spatial mass. These bounds use no limiting argument. -/
namespace Classification.General.UnitPrice

open Mass OrderedCharge

variable {b n A j G T F P V D N S B U W H : Nat}

theorem initial (hb : 2 ≤ b) (n : Nat) :
    cumulative (weight b) b (n+2) (b^n) = (b^(b-1))^2*(geom (weight b) b)^n := by
  have le := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : n ≤ n+2)
  rw [← levelMass_cumulative hb (valid hb) le,← levelMass_total hb (valid hb),← sumLevels_mul]
  apply sumLevels_congr
  intro i hi
  rw [levelMass_scale hb (weight b) hi 2,Nat.mul_comm]
  rfl

private theorem retained_arith (gp : 0 < P)
    (price : b^2*N < V*D) (sum : F+H = P) (cap : D*H ≤ N*P) :
    b^2*P < b^2*F + V*P := by
  have h : D*(b^2*H) < D*(V*P) := by
    calc
      _ = b^2*(D*H) := by ac_rfl
      _ ≤ b^2*(N*P) := Nat.mul_le_mul_left _ cap
      _ = b^2*N*P := by ac_rfl
      _ < V*D*P := Nat.mul_lt_mul_of_pos_right price gp
      _ = _ := by ac_rfl
  have := Nat.lt_of_mul_lt_mul_left h
  have eq := congrArg (fun n => b^2*n) sum
  dsimp only at eq
  rw [Nat.mul_add] at eq
  omega

theorem retained (hb : 11 ≤ b) (pos : 0 < A) (n : Nat) :
    let z := weight b
    b^2*(geom z b)^n < b^2*kept z b A n + errorNum b A*(geom z b)^n := by
  have base : 2 ≤ b := by omega
  have tail := heavy hb
  have high : b^(b-1) < geom (weight b) b := by omega
  have gp := geom_pos (valid base) (by omega : 0 < b)
  exact retained_arith
    (Nat.pow_pos gp)
    (loss_margin pos (by omega) (first_margin base) tail)
    (mass_partition base (valid base) A n)
    (loss_bound base (valid base) (Nat.le_of_lt high) A n)

theorem start_cost (heavy : b*T ≤ 2*G) (n : Nat) :
    b^2*(T^2*G^n) ≤ 4*G^(n+2) := by
  calc
    _ = (b*T)^2*G^n := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ ≤ (2*G)^2*G^n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left heavy _)
    _ = _ := by rw [Nat.mul_pow,Nat.pow_add,show 2^2=4 by decide]; ac_rfl

theorem time_cost (heavy : b*T ≤ 2*G) (n : Nat) :
    b^2*(G^(n+1)+T*G^n) ≤ (b^2+2*b)*G^(n+1) := by
  rw [Nat.mul_add,Nat.add_mul]
  apply Nat.add_le_add_left
  calc
    _ = b*(b*T)*G^n := by rw [Nat.pow_two]; ac_rfl
    _ ≤ b*(2*G)*G^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ heavy)
    _ = _ := by rw [Nat.pow_succ]; ac_rfl

theorem budget_gap (hb : 0 < b) (margin : Margin b A j)
    (paid : b^2*P < b^2*F + errorNum b A*P)
    (initial : b^2*U ≤ 4*P) (time : b^2*W ≤ (b^2+2*b)*P) :
    b^j*U+(b-1)^j*W < b^j*F := by
  have h : b^2*((b-1)^j*W+b^j*U) + b^j*(errorNum b A*P) ≤ b^j*(b^2*P) := by
    calc
      _ = (b-1)^j*(b^2*W)+b^j*(b^2*U)+b^j*(errorNum b A*P) := by
        rw [Nat.mul_add]; ac_rfl
      _ ≤ (b-1)^j*((b^2+2*b)*P)+b^j*(4*P)+b^j*(errorNum b A*P) :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ time)
          (Nat.mul_le_mul_left _ initial)) _
      _ = ((b^2+2*b)*(b-1)^j+(errorNum b A+4)*b^j)*P := by
        simp only [Nat.add_mul,Nat.mul_add]
        ac_rfl
      _ ≤ b^2*b^j*P := Nat.mul_le_mul_right _ margin
      _ = _ := by ac_rfl
  have gt := Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left paid (Nat.pow_pos hb))
  rw [Nat.mul_add (b^j),Nat.mul_left_comm (b^j) (b^2),Nat.add_comm ((b-1)^j*W)] at gt
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right gt)

end Classification.General.UnitPrice
