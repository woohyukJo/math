import Classification.General.GroupData

/-!
At a high carry, the signed lower bound may detach from the actual
path before the clock reaches the pivot. The recovery criterion
permits a delay of at most R clocks after the pivot. The label is
normalized at clock zero even for a late entry. -/
namespace Classification.General.Recover

def Law (r : Obstruction.Row) (a : Int) (E R first : Nat) : Prop :=
  ∀ {k W t i η : Nat} {x : Nat → Int},
    first ≤ k → r.b^k ∣ W → ¬ r.b^(k+1) ∣ W →
    t < W → W ≤ t + ((r.b-1)*k + E) → η < r.b →
    0 ≤ x t → (W : Int) ≤ x t + η → x t + η < (W : Int) + ↑(r.b^k : Nat) →
    x (t+1) + η < (W : Int) →
    Chart.Normal r.b (a+η) ⟨t,x t⟩ ↑(2^i*r.x : Nat) →
    (∀ j, t ≤ j → j < W+R → 0 ≤ x j →
      x (j+1) = Chart.positive r.b (a+η) j (x j).toNat) →
    ∃ s, W ≤ s ∧ s ≤ W+R ∧ (W : Int) ≤ x s + η ∧ ∀ j, t ≤ j → j ≤ s → 0 ≤ x j

end Classification.General.Recover
