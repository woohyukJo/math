import ZeroCycle.Flow
namespace ZeroCycle.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def Word (H U n : Nat) (aligned : Bool) :=
  ∀ (c l t : Nat) (v : Nat → Nat), l≤t → t≤n → v l≤H →
    R.Flow c l t v → (aligned=true → R.Aligned c l t v) →
    v t≤U ∧ (t=n → v t≤H)

theorem smallWord {h : Nat} {flag : Bool}
    (mode : (h=R.floor ∧ flag=true) ∨ (h=R.H ∧ flag=true)) :
    R.Word h (2*R.B) (b^4) flag := by
  intro c l t v lt ht init tr phase
  have fl := R.floorGrowth
  have bh := R.Hbounds
  have size := R.squareLarge
  have big := R.Blarge
  have large := R.Llarge
  have range := R.rangeBound
  have low : h ≤ R.M := by omega
  have stable (x : Nat) (hx : x≤h) : R.F x+4 ≤ h+2*D := by
    rcases mode with e|e
    · have := R.starDigit (x:=x) (by omega)
      unfold F;omega
    rw [e.1] at hx ⊢
    exact R.Hbound hx
  have quiet (hcost : ∀ i, l≤i → i<t →
      (2*D≤R.s i+c+4 ∨ h=R.floor ∧ 2*D≤R.s i+c+5)) :
      v t≤2*R.B ∧ (t=b^4 → v t≤h) := by
    have aux (j : Nat) (hj : l≤j) (u : j≤t) : v j≤h := by
      induction hj with
      | refl => exact init
      | @step j hj ih =>
        change v (j+1) ≤ h
        have e := ih (by omega)
        have a := tr j hj u
        have r := stable _ e
        rcases hcost _ hj u with w|w
        · omega
        have := R.starDigit (x:=v j) (by omega)
        unfold F at a
        omega
    have := aux t lt (by omega)
    omega
  by_cases high : 2*D<c
  · exact quiet (by intro i _ _;omega)
  by_cases short : b^4<l+5*R.M
  · apply quiet
    intro i li it
    have := R.floorTail i (by omega) (by omega)
    omega
  have al := phase (show flag=true by rcases mode with h|h <;> exact h.2)
  have first : v l≤R.M := by omega
  have a := R.shiftedCap (c:=c) (by omega)
    (fun i hi hu => Nat.le_of_eq (tr i (by omega) hu)) al first
  have peak (i : Nat) (p : l≤i) (u : i≤t) : v i<2*R.B-1 := by
    have m := (a i p u (by omega)).1
    have := Nat.mul_le_mul_left (3*D) (by omega : i+c-b^4≤2*D)
    omega
  refine ⟨by have := peak t (by omega) (by omega);omega,?_⟩
  intro e
  subst t
  apply False.elim
  apply R.forceReturn (v:=v)
  · have g := (a (b^4-5*R.M) (by omega) (by omega) (by omega)).1
    rw [show b^4-5*R.M+c-b^4=0 by omega,Nat.mul_zero] at g
    omega
  intro i hi hu
  have d := R.belowTwo _ (peak i (by omega) (by omega))
  have t := tr i (by omega) hu
  unfold F at t
  exact ⟨R.alignedSlope al _ (by omega) hu,by omega⟩

end ZeroCycle.Radix
