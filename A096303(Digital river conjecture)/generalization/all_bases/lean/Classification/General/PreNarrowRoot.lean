import Classification.General.LevelMass

/-!
A rational point just above the positive root of F(z)=1,
where F(z)=(1+...+z^(b-1))z^m. Work on a uniform grid and use
a polynomial increment estimate. The grid is only an existence
argument and is never enumerated.
-/
namespace Classification.General.PreNarrow
open Mass

def F (b m : Nat) (z : Weight) := geom z b*z.n^m
def D (b m : Nat) (z : Weight) := z.q^(b-1)*z.q^m

variable {b m n q j k : Nat} {z : Weight}

private def poly (q n m b : Nat) := geomSum ⟨n,q⟩ b*n^m

private theorem start (q n m : Nat) : poly q n m 1 = n^m := by
  simp [poly,geomSum]

private theorem step (q n m b : Nat) :
    poly q n m (b+1) = q*poly q n m b+n^(b+m) := by
  rw [poly,poly,geomSum,Nat.add_mul,Nat.mul_assoc,Nat.pow_add]

private theorem at_one (q m j : Nat) : poly q q m (j+1) = (j+1)*q^(j+m) := by
  induction j with
  | zero => rw [start,Nat.zero_add,Nat.one_mul,Nat.zero_add]
  | succ j ih =>
    rw [step q q m (j+1),ih,Nat.succ_mul (j+1)]
    have eq : q^(j+1+m)=q*q^(j+m) := by
      rw [show j+1+m=j+m+1 by omega,Nat.pow_succ']
    rw [eq]
    exact congrArg (·+q*q^(j+m)) (Nat.mul_left_comm _ _ _)

private theorem power_step (hq : n+1 ≤ q) (k : Nat) :
    q*(n+1)^k ≤ q*n^k+k*q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = q*(n+1)^k*n + q*(n+1)^k := by
        rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_add,Nat.mul_assoc]
      _ ≤ (q*n^k+k*q^k)*n + q*q^k := Nat.add_le_add
        (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))
      _ ≤ q*n^k*n+k*q^k*q+q*q^k := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) _
      _ = _ := by
        rw [Nat.succ_mul k,Nat.pow_succ n,Nat.pow_succ q]
        simp only [Nat.add_assoc,Nat.mul_assoc]
        rw [Nat.mul_comm q (q^k)]

private theorem increment (hq : n+1 ≤ q) (m j : Nat) :
    q*poly q (n+1) m (j+1) ≤ q*poly q n m (j+1)+(j+1)*(j+m)*q^(j+m) := by
  induction j with
  | zero => simpa only [start,Nat.zero_add,Nat.one_mul] using power_step hq m
  | succ j ih =>
    have first : q*(q*poly q (n+1) m (j+1)) ≤
        q*(q*poly q n m (j+1))+(j+1)*(j+1+m)*q^(j+1+m) := by
      apply Nat.le_trans (Nat.mul_le_mul_left _ ih)
      rw [Nat.mul_add,show j+1+m=j+m+1 by omega,Nat.pow_succ' (n:=j+m)]
      apply Nat.add_le_add_left
      rw [Nat.mul_left_comm q]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have second := power_step hq (j+1+m)
    rw [step q (n+1) m (j+1),step q n m (j+1),Nat.mul_add q,Nat.mul_add q,
      Nat.succ_mul (j+1) (j+1+m),Nat.add_mul]
    omega

/-- Select the first grid point at which the polynomial passes
the threshold. Monotonicity is not needed for this finite search. -/
private theorem crossing (pos : 0 < q) (hm : 1 ≤ m) (j : Nat) :
    ∃ n, n+1 ≤ q ∧ poly q n m (j+1) < q^(j+m) ∧
      q^(j+m) ≤ poly q (n+1) m (j+1) := by
  have base : poly q 0 m (j+1) < q^(j+m) := by
    rw [poly,Nat.zero_pow (by omega : 0 < m),Nat.mul_zero]
    exact Nat.pow_pos pos
  have endpt : q^(j+m) ≤ poly q q m (j+1) := by
    rw [at_one]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
  suffices all : ∀ t, q^(j+m) ≤ poly q t m (j+1) →
      ∃ n, n+1 ≤ t ∧ poly q n m (j+1) < q^(j+m) ∧
        q^(j+m) ≤ poly q (n+1) m (j+1) from all q endpt
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro h
    by_cases passed : q^(j+m) ≤ poly q t m (j+1)
    · obtain ⟨n,le,low,high⟩ := ih passed
      exact ⟨n,by omega,low,high⟩
    exact ⟨t,Nat.le_refl _,Nat.lt_of_not_ge passed,h⟩

private theorem error {u v B C R : Nat} (_hq : 0 < q) (large : C*B < q)
    (pos : 0 < R) (low : u < R) (_high : R ≤ v)
    (jump : q*v ≤ q*u+B*R) : C*(v-R)<R := by
  apply Nat.lt_of_mul_lt_mul_left (a:=q)
  have price : q*(v-R) ≤ B*R := by
    have := Nat.mul_le_mul_left q (Nat.le_of_lt low)
    rw [Nat.mul_sub]
    omega
  rw [Nat.mul_left_comm]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ price)
    (by rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right large pos)

theorem rational_root (hb : 2 ≤ b) (hm : 1 ≤ m) :
    ∃ z : Weight, z.Valid ∧ D b m z ≤ F b m z ∧
      b*b^b*(F b m z-D b m z) < D b m z := by
  let C := b*b^b
  let j := b-1
  let B := (j+1)*(j+m)
  let q := C*B+1
  have pos : 0 < q := Nat.succ_pos _
  have enough : C*B < q := Nat.lt_succ_self _
  have large : 0 < q^(j+m) := Nat.pow_pos pos
  have size : j+1=b := by unfold j; omega
  obtain ⟨n,fit,below,above⟩ := crossing pos hm j
  have close := error pos enough large below above (increment fit m j)
  have strict : n+1 < q := by
    by_cases eq : n+1=q
    · have eq' : poly q (n+1) m (j+1)=(j+1)*q^(j+m) := by
        conv => lhs; arg 2; rw [eq]
        exact at_one _ _ _
      rw [eq'] at close
      have size' := Nat.mul_le_mul_right (q^(j+m)) (by omega : 2 ≤ j+1)
      have hp : 0 < C := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have h := Nat.le_mul_of_pos_left ((j+1)*q^(j+m)-q^(j+m)) hp
      omega
    omega
  let z : Weight := ⟨n+1,q⟩
  have hz : z.Valid := ⟨Nat.succ_pos _,strict⟩
  have value : F b m z = poly q (n+1) m (j+1) := by
    rw [F,geom_eq_sum hz,size]
    rfl
  have den : D b m z = q^(j+m) := (Nat.pow_add _ _ _).symm
  exact ⟨z,hz,by rw [value,den];exact above,by rw [value,den];exact close⟩

end Classification.General.PreNarrow
