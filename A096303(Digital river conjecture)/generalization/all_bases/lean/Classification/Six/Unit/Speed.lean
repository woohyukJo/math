import Classification.Six.Unit.Control
import Classification.Six.Unit.Line

namespace Classification.Six.Unit

/-- Uniform finite-horizon estimate, with slack for a restart anywhere
    on the clock and for subtracting an additional constant d. -/
theorem speed {a h d i j x y : Nat} (ha : a=1 ∨ a=2) (hh : 38≤h)
    (time : j≤6^h) (low : x≤20*h) (tag : Tagged a a d i x)
    (path : Track a d i x j y) : y≤j+2*6^(h-8)+4 := by
  by_cases last : d%5≤y
  · obtain ⟨_,t,q⟩ := relaxExact (by omega) tag path last
    have rule : Bound a a 0 (6^(h-8)) (25*(h-8)+100)
        (2*6^(h-8)-1) (6^(h-8)+(25*(h-8)+100)) := by
      intro i j x y limit small s p
      have b := word ha (delay ha) (by omega : 30≤h-8) limit small s p
      exact ⟨b.1,fun e => by have := b.2 e;omega⟩
    have := line ha (by omega : 1≤h-8) (by omega) rule
      (by rwa [Nat.sub_add_cancel (by omega : 8≤h)] : j≤6^(h-8+8)) (by omega) t q
    omega
  omega

end Classification.Six.Unit
