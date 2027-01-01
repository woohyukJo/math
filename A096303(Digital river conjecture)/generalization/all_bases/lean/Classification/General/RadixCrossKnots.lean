import Classification.General.RadixCrossPotential

/-! The thresholds are attained integers below the cap. No compactness assumption on the family of trajectories is needed. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

variable {τ : Nat → Nat}

theorem Steps.drop (run : Steps b D allow (n+1) d) : Steps b D allow n d := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    obtain ⟨v,y,first,eq,next⟩ := run
    exact ⟨v,y,first,eq,ih next⟩

def Eligible (b : Nat) (D : Int) (allow : Int → Prop) (L n d : Nat) :=
  L≤d ∨ Steps b D allow n d

theorem least (b : Nat) (D : Int) (allow : Int → Prop) (L n : Nat) :
    ∃ d, Eligible b D allow L n d ∧ ∀ y, Eligible b D allow L n y → d≤y :=
  minimum ⟨L,.inl (Nat.le_refl _)⟩

noncomputable def knot (b : Nat) (D : Int) (allow : Int → Prop) (L n : Nat) :=
  Classical.choose (least b D allow L n)

structure Knots (b : Nat) (D : Int) (allow : Int → Prop) (L : Nat) (τ : Nat → Nat) : Prop where
  active : ∀ n, Eligible b D allow L n (τ n)
  min : ∀ n y, Eligible b D allow L n y → τ n≤y

theorem knots (b : Nat) (D : Int) (allow : Int → Prop) (L : Nat) :
    Knots b D allow L (knot b D allow L) :=
  ⟨fun n => (Classical.choose_spec (least b D allow L n)).1,
   fun n => (Classical.choose_spec (least b D allow L n)).2⟩

namespace Knots
variable (law : Knots b D allow L τ)
include law

theorem zero : τ 0=0 := Nat.eq_zero_of_le_zero (law.min 0 0 (.inr trivial))

theorem le (i : Nat) : τ i≤L := law.min _ _ (.inl (Nat.le_refl _))

theorem step (i : Nat) : τ i≤τ (i+1) := by
  rcases law.active (i+1) with cap|long
  · exact law.min _ _ (.inl cap)
  exact law.min _ _ (.inr (Steps.drop long))

theorem mono (le : i≤j) : τ i≤τ j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (law.step _)

theorem witness (live : τ (i+1)<L) :
    ∃ v y, Reaches b 0 v (D+↑(τ (i+1))) allow ∧ y+v=τ (i+1)+1 ∧ τ i≤y := by
  obtain ⟨v,y,hit,eq,more⟩ := (law.active (i+1)).resolve_left (by omega)
  exact ⟨v,y,hit,eq,law.min _ _ (.inr more)⟩
end Knots
end Crossing

end Classification.General.Radix
