import Classification.General.Chart

/-! Interface for the phase-free recovery in DigitWitness §3. -/
namespace Classification.General.WideRecover

def Law (b : Nat) (A : Int) : Prop :=
  ∀ {k Y t : Nat} {x : Nat → Int},
    b+4 ≤ k → b^k ∣ Y → ¬ b^(k+1) ∣ Y →
    t < Y → Y ≤ t+(b-1)*k →
    (Y:Int) ≤ x t → x t < (Y:Int)+↑(b^k : Nat) → x (t+1) < (Y:Int) →
    (∀ j, t ≤ j → j < Y+20*b → 0 ≤ x j →
      x (j+1) = Chart.positive b A j (x j).toNat) →
    ∃ s, Y ≤ s ∧ s ≤ Y+20*b ∧ (Y:Int) ≤ x s ∧ ∀ j, t ≤ j → j ≤ s → 0 ≤ x j

end Classification.General.WideRecover
