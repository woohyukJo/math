import Classification.General.OrderedCharge

/-!
A phase-free instance of the ordered potential. Give each unit of a
spatial row exactly the adjusted weight of that row. The edge cost
reduces to the elementary maximum of j*((b-1)/b)^j at j=b-1,b.
-/
namespace Classification.General.WideReverse

open Mass OrderedCharge

variable {b j w n X Y u v : Nat} {z : Weight} {δ : Int}

/-- Bernoulli's inequality on a single digit. -/
theorem bernoulli (hb : 2 ≤ b) (j : Nat) :
    (b-j)*b^j ≤ b*(b-1)^j := by
  have h := power_difference (q:=b) (n:=b-1) (by omega) j
  rw [Nat.sub_mul,Nat.mul_comm b (b^j),Nat.mul_comm b ((b-1)^j)]
  omega

theorem lift_cost (hb : 2 ≤ b) :
    3*b^(b/4) ≤ 4*(b-1)^(b/4) := by
  have h := Nat.mul_le_mul_left 4 (bernoulli hb (b/4))
  have below := Nat.mul_le_mul_right (b^(b/4)) (by omega : 3*b ≤ 4*(b-b/4))
  rw [← Nat.mul_assoc,← Nat.mul_assoc 4 b] at h
  have le := Nat.le_trans below h
  rw [Nat.mul_comm 3 b,Nat.mul_comm 4 b,Nat.mul_assoc,Nat.mul_assoc b] at le
  exact Nat.le_of_mul_le_mul_left le (by omega)

theorem after_peak (_hb : 2 ≤ b) (j : Nat) :
    (b+j)*(b-1)^j ≤ b*b^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have fee : (b+j+1)*(b-1) ≤ (b+j)*b := by
      rw [Nat.mul_sub,Nat.mul_one,Nat.succ_mul]
      omega
    calc
      _ = (b+j+1)*(b-1)*(b-1)^j := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (b+j)*b*(b-1)^j := Nat.mul_le_mul_right _ fee
      _ = (b+j)*(b-1)^j*b := by ac_rfl
      _ ≤ b*b^j*b := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

theorem price (hb : 2 ≤ b) (hw : w < b) (d : Int) :
    Quote (weight b) d.toNat b (↑w-d) := by
  have hz := OrderedCharge.valid hb
  by_cases neg : d ≤ 0
  · simp [Quote,Compare,Int.toNat_of_nonpos neg]
  let J := d.toNat
  by_cases left : J ≤ b
  · have h : Compare (weight b) J b 0 (b-J) := by
      change J*(b-1)^0*b^(b-J) ≤ b*b^0*(b-1)^(b-J)
      rw [Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one]
      simpa only [Nat.sub_sub_self left] using bernoulli hb (b-J)
    exact Compare.move hz h (by unfold J at *; omega)
  have h : Compare (weight b) J b (J-b) 0 := by
    change J*(b-1)^(J-b)*b^0 ≤ b*b^(J-b)*(b-1)^0
    rw [Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one]
    simpa only [Nat.add_sub_of_le (by omega : b ≤ J)] using after_peak hb (J-b)
  exact Compare.move hz h (by unfold J at *; omega)

def unit (b : Nat) : Data := ⟨0,1,4,b,fun _ i => i⟩

theorem unit_certificate (hb : 11 ≤ b) : Certificate b (fun _ => True) (unit b) := by
  refine ⟨hb,Nat.zero_le _,by change 0 < b; omega,by change 1 ≤ 1 ∧ 1 ≤ 9; decide,by rfl,?_,?_⟩
  · intro d _ i hi
    change i ≤ 1*b
    omega
  intro d _ w hw v _ l _ _ _
  change Quote (weight b) (l*b+v-w).toNat b (↑(0:Nat)+w-jump b w v l)
  rw [Int.ofNat_zero,Int.zero_add,Int.mul_comm l]
  exact price (by omega) hw (jump b w v l)

def V (b n x : Nat) := integral (weight b) b 4 n b x

theorem position (_hb : 2 ≤ b) (d x : Nat) :
    (unit b).atRow (x/b) d (x%b) = x := by
  change x/b*b+x%b=x
  rw [Nat.mul_comm,Nat.div_add_mod]

theorem gain (hb : 11 ≤ b) (hx : X/b < b^n) :
    Quote (weight b) (V b n Y-V b n X)
      (b*levelMass (weight b) b n (X/b)) (↑(X%b : Nat)-((Y:Int)-X)) := by
  let d := (((Y:Int)-X-1)%↑(b-1 : Nat)).toNat
  have pos : 0 < b := by omega
  have label : (jump b (X%b) (Y%b) (↑(Y/b:Nat)-↑(X/b:Nat))-1)%↑(b-1 : Nat) = d := by
    rw [jump_eq,show (↑d:Int) = ((Y:Int)-X-1)%↑(b-1 : Nat) from
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have ok := (unit_certificate hb).step (d:=d) trivial trivial
    (Nat.mod_lt X pos) (Nat.mod_lt Y pos) hx label
  dsimp only at ok
  rw [position (by omega) _ Y,position (by omega) _ X,jump_eq] at ok
  change Quote (weight b) _ _ (↑(0:Nat)+↑(X%b:Nat)-((Y:Int)-X)) at ok
  rwa [Int.ofNat_zero,Int.zero_add] at ok

end Classification.General.WideReverse
