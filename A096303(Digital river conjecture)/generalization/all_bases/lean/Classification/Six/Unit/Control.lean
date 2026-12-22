import Classification.Six.Cell.Window
import Classification.Six.Unit.Shift
import Classification.Six.Unit.Word

namespace Classification.Six.Unit
variable {a r : Nat}

theorem delay (ha : a=1 ∨ a=2) : Delay a := by
  intro r i j x y hr small time tag path
  have big : 300*(r-6)+600<6^(r-6) := Reverse.growth R _ (by omega)
  rcases ha with rfl|rfl
  · obtain ⟨s,q⟩ := shift tag path
    exact Cell.window (by omega : 10≤r) (.inl rfl) (by omega) (by omega) s q
  exact Cell.window (by omega : 10≤r) (.inl rfl) (by omega) (by omega) tag path

/-- Translated portions may start inside a word. Undoing the translation
    costs at most four additional units of height. -/
theorem control (ha : a=1 ∨ a=2) (hr : 30≤r) (d : Nat) :
    Bound a a d (6^r) (25*r+100) (2*6^r+3) (6^r+(5*r+12)) := by
  intro i j x y time small tag path
  have z : d%5≤4 := by omega
  have : 0<6^r := R.pow_pos _
  by_cases last : d%5≤y
  · obtain ⟨_,t,q⟩ := relaxExact (by omega) tag path last
    have g := word ha (delay ha) hr time (by omega) t q
    exact ⟨by omega,fun e => by have := g.2 e;omega⟩
  omega

end Classification.Six.Unit
