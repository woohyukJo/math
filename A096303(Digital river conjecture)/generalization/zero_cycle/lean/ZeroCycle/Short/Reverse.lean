import ZeroCycle.Short.Words
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

/-- At index i, use f(i+1) before the update and f(i) afterward. -/
def Rev (C : Int) (H U : Nat) (aligned : Bool) :=
  ∀ c : Int, c≤C → ∃ f : Nat → Nat, ∀ i,
    H≤f i ∧ f i≤U ∧ ∀ x≤f (i+1),
      (aligned=true → R.EqD x ((i:Int)-c-1)) →
      (R.F x:Int)+c ≤ (f i:Int)+R.s i

theorem revMono {C C' : Int} {H H' U U' : Nat} {flag : Bool} (r : R.Rev C H U flag)
    (c : C'≤C) (l : H'≤H) (u : U≤U') : R.Rev C' H' U' flag := by
  intro j hj
  obtain ⟨f,hf⟩ := r j (by omega)
  exact ⟨f,fun i => ⟨Nat.le_trans l (hf i).1,Nat.le_trans (hf i).2.1 u,(hf i).2.2⟩⟩


end ZeroCycle.Short.Radix
