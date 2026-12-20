import PowerFamily.Digits
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

/-- Equality modulo D, with a signed witness. -/
def EqD (x y : Int) := ∃ n : Int, x=y+(D:Int)*n

variable {R}
theorem EqD.refl (x : Int) : R.EqD x x := ⟨0,by simp⟩
theorem EqD.symm {x y : Int} (h : R.EqD x y) : R.EqD y x := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨-n,by rw [Int.mul_neg];omega⟩
theorem EqD.trans {x y z : Int} (a : R.EqD x y) (c : R.EqD y z) : R.EqD x z := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := c
  exact ⟨m+n,by rw [Int.mul_add];omega⟩
theorem EqD.add {x y z w : Int} (a : R.EqD x y) (c : R.EqD z w) :
    R.EqD (x+z) (y+w) := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := c
  exact ⟨n+m,by rw [Int.mul_add];omega⟩
theorem EqD.sub {x y z w : Int} (a : R.EqD x y) (c : R.EqD z w) :
    R.EqD (x-z) (y-w) := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := c
  exact ⟨n-m,by rw [Int.mul_sub];omega⟩
theorem EqD.offset {x y : Int} (a : R.EqD x y) (z : Int) : R.EqD (x+z) (y+z) :=
  a.add (.refl z)
theorem EqD.step {x y : Int} (a : R.EqD x y) (l : y<x) : y+(D:Int) ≤ x := by
  obtain ⟨n,rfl⟩ := a
  have p : 0<(D:Int) := by have := R.dPos;omega
  have hn : 1≤n := by
    by_cases h : n≤0
    · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt p);rw [Int.mul_zero] at this;omega
    omega
  have := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt p)
  rw [Int.mul_one] at this
  omega

theorem EqD.small {x y : Int} (a : R.EqD x y) (l : 0 ≤ x) (u : x < D)
    (l' : 0 ≤ y) (u' : y < D) : x=y := by
  by_cases h : y<x
  · have := a.step h;omega
  by_cases g : x<y
  · have := a.symm.step g;omega
  omega

variable (R)

theorem digitPhase (x : Nat) : R.EqD x (R.s x) := by
  obtain ⟨j,e⟩ := R.congrS x
  exact ⟨j,by omega⟩

theorem powPhase (m : Nat) : R.EqD (b^m:Nat) 1 := by
  have := R.digitPhase (b^m)
  rw [R.powSum] at this
  exact this

theorem phaseRep (x : Int) : ∃ r : Nat, r < D ∧ R.EqD r x := by
  have p : 0<(D:Int) := by have := R.dPos;omega
  have h := Int.emod_lt_of_pos x p
  have l := Int.emod_nonneg x (by omega : (D:Int)≠0)
  refine ⟨(x%D).toNat,by omega, -(x/D),?_⟩
  rw [Int.mul_neg]
  have := Int.ediv_add_emod x D
  omega

theorem monotone {x y : Nat} (a : R.EqD x y) (le : x≤y) (h : y<b^3) : R.F x ≤ R.F y := by
  obtain ⟨n,e⟩ := a.symm
  have nn : 0 ≤ n := by
    by_cases l : n ≤ -1
    · have p := R.dPos
      have := Int.mul_le_mul_of_nonneg_left l (by omega : (0:Int) ≤ D)
      rw [Int.mul_neg,Int.mul_one] at this
      omega
    omega
  have z : y=x+D*n.toNat := by
    have hn : (n.toNat:Int)=n := by omega
    have d : ((D*n.toNat:Nat):Int)=(D:Int)*n := by rw [Int.natCast_mul,hn]
    omega
  rw [z] at h ⊢
  exact R.monotoneMany _ _ h

/-- Discrepancies double at each step, so powers of two eventually erase them. -/
theorem erase (z : Nat → Int)
    (h : ∀ j<R.a, R.EqD (z (j+1)) (2*z j)) : R.EqD (z R.a) 0 := by
  have aux (j : Nat) (l : j≤R.a) : R.EqD (z j) ((2:Int)^j*z 0) := by
    induction j with
    | zero => simp;exact .refl _
    | succ j ih =>
      apply (h j l).trans
      have a := ih (by omega)
      have twice := a.add a
      rw [Int.pow_succ,Int.mul_comm ((2:Int)^j),Int.mul_assoc]
      rw [show 2*z j=z j+z j by omega,show 2*((2:Int)^j*z 0)=_ by exact (show 2*((2:Int)^j*z 0) = (2:Int)^j*z 0 + (2:Int)^j*z 0 by omega)]
      exact twice
  apply (aux _ (Nat.le_refl _)).trans
  exact ⟨z 0,by rw [Int.zero_add,R.power,Int.natCast_pow];rfl⟩
end PowerFamily.Radix
