import Classification.Six.Fast.Launch
import Classification.Six.Unit.Speed
import Classification.Six.Complete
import Classification.Seven.Exact
import Classification.Seven.Grid.Shift
import Classification.Seven.Terminal.Reduction
import Classification.Seven.Early.Trigger
import Classification.Seven.Late.Force
import Classification.Seven.Lag
import Classification.Decimal.Front.Wide
import Classification.Decimal.Complete
import Classification.OctalComplete

namespace Classification

theorem sufficient (a d : Nat) : Universal (2^a+1) d := by
  match a with
  | 0 => exact base2 d
  | 1 => exact base3 d
  | 2 => exact base5 d
  | 3 => exact base9 d
  | a+4 => exact large _ (by omega) d

/-- The classification holds separately at each fixed drift. -/
theorem classification (b : Nat) (hb : 2≤b) (d : Nat) :
    Universal b d ↔ ∃ a : Nat, b=2^a+1 := by
  refine ⟨necessary hb,?_⟩
  rintro ⟨a,rfl⟩
  exact sufficient a d

theorem statement : Statement := classification

theorem ordinary (b : Nat) (hb : 2≤b) :
    (∀ x y, 0<x → 0<y → Meet b 0 x y) ↔ ∃ a : Nat, b=2^a+1 := by
  simpa [Universal,Permitted] using classification b hb 0

theorem allDrifts (b : Nat) (hb : 2≤b) :
    (∀ d, Universal b d) ↔ ∃ a : Nat, b=2^a+1 := by
  exact ⟨fun h => (classification b hb 0).mp (h 0),fun h d => (classification b hb d).mpr h⟩

end Classification
