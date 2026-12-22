import Quaternary.Phases
namespace Quaternary

theorem zeroTargets {x r : Nat} (hx : 0<x) (mx : x%3=0) (hr : x ≤ r) : Meet x (X r+2) := by
  obtain ⟨j,hj,e⟩ := coversScale r x hx hr
  have := (sameMod e).mp mx
  have := Xmod r
  rwa [show j=2 by omega] at e

theorem zeroClass {x y : Nat} (hx : 0<x) (hy : 0<y) (mx : x%3=0) (my : y%3=0) : Meet x y :=
  (zeroTargets (r := x+y) hx mx (by omega)).trans (zeroTargets hy my (by omega)).symm

def Compatible (x y : Nat) := ∃ i j : Nat, (2^i*x)%3 = (2^j*y)%3

theorem powTwo (x i : Nat) : (2^i*x)%3=0 ↔ x%3=0 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc];omega

theorem labels (x y : Nat) : Compatible x y ↔ (x%3=0 ↔ y%3=0) := by
  constructor
  · rintro ⟨i,j,h⟩
    rw [← powTwo x i,← powTwo y j,h]
  intro h
  by_cases eq : x%3=y%3
  · exact ⟨0,0,by simpa using eq⟩
  exact ⟨1,0,by simp only [Nat.pow_zero,Nat.pow_one,Nat.one_mul];omega⟩

def GDRC4 := ∀ x y, 0<x → 0<y → (Meet x y ↔ Compatible x y)

theorem criterion : GDRC4 ↔ ∀ n : Nat, ∃ r ≥ n, Meet (X r) (X r+1) := by
  rw [← pairCriterion]
  constructor
  · intro h
    refine ⟨1,3,by decide,by decide,?_⟩
    intro x hx
    by_cases l : x%3=0
    · exact .inr ((h x 3 hx (by decide)).mpr ((labels _ _).mpr (by omega)))
    exact .inl ((h x 1 hx (by decide)).mpr ((labels _ _).mpr (by omega)))
  intro h x y hx hy
  rw [labels]
  refine ⟨sameMod,?_⟩
  intro e
  by_cases l : x%3=0
  · exact zeroClass hx hy l (e.mp l)
  exact twoMeet hx hy l (by omega) h

end Quaternary
