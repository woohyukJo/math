import Classification.Six.Grid.Route
import Classification.Six.One.Window
import Classification.Six.Cell.Window

namespace Classification.Six

/-- The three input-clock exclusions used after the first base-six
    crossing. The end clock j is one greater than the last input. -/
theorem windows {h i j x y : Nat} (hh : 88≤h) (small : x≤6^(h-18)) :
    (j≤6^(h-1)+6^(h-7)+1 → Tagged 2 2 0 i x → Track 2 0 i x j y → y<6^h) ∧
    (j≤6^(h-1)+6^(h-7)+1 → One.Mark 3 i x → Path 3 i x j y → y<6^h) ∧
    (9*j≤2*6^h+9 → Tagged 2 3 0 i x → Track 3 0 i x j y → y<6^h) := by
  have bound : x<6^(h-6) :=
    Nat.lt_of_le_of_lt small (R.powStrict (by omega : h-18<h-6))
  have extra : 6^(h-7)<6^(h-6) := R.powStrict (by omega : h-7<h-6)
  exact ⟨fun t => Cell.window (by omega) (.inl rfl) bound (by omega),
    fun t => One.window (by omega) bound (by omega),fun t => Grid.window hh small t⟩

end Classification.Six
