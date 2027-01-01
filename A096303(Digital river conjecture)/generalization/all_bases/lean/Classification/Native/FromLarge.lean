import Classification.General.RadixRemaining
import Classification.Native.Through256

/-!
The all-base theorem below is conditional. It combines the completed
finite range with the comparison input for stable nonzero cycles.
No axiom, instance or native evaluation supplies that input.
-/
namespace Classification

open General

/-- For a fixed base only the comparison data at this base are needed.
The odd part one has no nonzero stable cycle. -/
theorem exactOfLarge {b a m : Nat} (hb : 2≤b) (factor : b-1=2^a*m)
    (odd : m%2=1) (data : 257≤b → 1<m → Radix.BaseInputs b m)
    (e : Nat) : ExactCycles b m e := by
  by_cases small : b≤256
  · exact through256 hb small e factor
  have high : 257≤b := by omega
  by_cases one : m≤1
  · exact (Radix.trivial_factor one).classify high factor odd e
  exact (data high (by omega)).classify high factor odd e

/-- The only additional hypothesis is the family of local estimates
for large bases. In particular, it is independent of the drift. -/
theorem meetOfRemaining (src : Radix.Remaining) {b a m e x y : Nat}
    (hb : 2≤b) (factor : b-1=2^a*m) (odd : m%2=1)
    (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ i : Nat, 2^i*(x+e)%m=(y+e)%m :=
  (exactCycles_iff_power odd).mp (exactOfLarge hb factor odd
    (fun high nontrivial => (src b a m high factor odd nontrivial).inputs) e) x y hx hy

end Classification
