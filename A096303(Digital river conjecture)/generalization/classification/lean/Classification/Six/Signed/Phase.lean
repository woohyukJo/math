import Classification.Six.Signed.Path

namespace Classification.Six.Signed
variable {K e C t u v : Nat} {x y z : Int}

/-- The coefficient condition is used only on the negative branch. -/
theorem stepPhase (ok : (K+1)%5=e%5) (C t : Nat) (x : Int) :
    phase C t (step K e C (t+1) x)=phase C (t+1) x := by
  let a := (x-((t+1:Nat):Int)+C+2)%5
  have residueEq : ((step K e C (t+1) x-(t:Int)+C+2)%5).toNat=(2*a.toNat)%5 := by
    unfold step a
    rw [Nat.add_sub_cancel]
    split
    · have := residue x.toNat
      have := residue t
      omega
    have := residue (-1-x).toNat
    have := residue (t+e)
    omega
  unfold phase
  rw [residueEq,Nat.mul_mod_mod,Nat.pow_succ,Nat.mul_assoc]

theorem Path.preserve (p : Path K e C t x u y) (ok : (K+1)%5=e%5) :
    phase C u y=phase C t x := by
  induction p with
  | refl => rfl
  | next _ ih => exact ih.trans (stepPhase ok _ _ _)

theorem Path.cut (p : Path K e C t x u y) (lo : u≤v) (hi : v≤t) :
    ∃ z, Path K e C t x v z ∧ Path K e C v z u y := by
  induction p with
  | refl t x =>
    rw [show v=t by omega]
    exact ⟨_,.refl _ _,.refl _ _⟩
  | @next t u x y r ih =>
    by_cases last : v=t+1
    · subst v;exact ⟨_,.refl _ _,.next r⟩
    obtain ⟨z,p,q⟩ := ih lo (by omega)
    exact ⟨z,.next p,q⟩

theorem descend (K e C : Nat) (x : Int) (le : u≤t) :
    ∃ y, Path K e C t x u y := by
  induction t generalizing x with
  | zero =>
    rw [show u=0 by omega]
    exact ⟨_,.refl _ _⟩
  | succ t ih =>
    by_cases last : u=t+1
    · rw [last];exact ⟨_,.refl _ _⟩
    obtain ⟨y,p⟩ := ih (step K e C (t+1) x) (by omega)
    exact ⟨y,.next p⟩

theorem Path.unique (p : Path K e C t x u y) (q : Path K e C t x u z) : y=z := by
  induction p with
  | refl =>
    cases q with
    | refl => rfl
    | next r => have := r.order;omega
  | next r ih =>
    cases q with
    | refl => have := r.order;omega
    | next s => exact ih s

/-- Propagate a clock-dependent invariant in descending order. -/
theorem Path.along (p : Path K e C t x u y) (P : Nat → Int → Prop)
    (start : P t x)
    (advance : ∀ j w, u≤j → j<t → P (j+1) w → P j (step K e C (j+1) w)) :
    P u y := by
  induction p with
  | refl => exact start
  | @next t u x y r ih =>
    exact ih (advance t x r.order (by omega) start)
      (fun j w a b => advance j w a (by omega))

end Classification.Six.Signed
