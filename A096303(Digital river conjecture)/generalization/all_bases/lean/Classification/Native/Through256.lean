import Classification.General.PreExtractLaw
import Classification.Native.PreHold
import Classification.Native.Through127

/-!
Classification up to radix 256 at every fixed nonnegative drift.
The final signed comparison uses no native evaluation. The combined
result retains the native arithmetic inputs to the record estimates.
-/
namespace Classification

namespace Native
open General

theorem broad {b a m : Nat} (hb : 128 ≤ b) (top : b ≤ 256)
    (factor : b-1=2^a*m) (odd : m%2=1) : ∀ e, ExactCycles b m e := by
  apply from_intervals hb top factor odd
  intro r D mem key
  exact PreFast.Extract.intervals mem (by omega) (Block.all_speeds mem)

end Native

/-- Both orbits are allowed different numbers of iterations before
they meet. Removing an arbitrary power of two from b-1 leaves the
same intersection criterion for their doubling orbits. -/
theorem through256 {b a m : Nat} (hb : 2 ≤ b) (top : b ≤ 256) (e : Nat)
    (factor : b-1=2^a*m) : ExactCycles b m e := by
  by_cases small : b ≤ 127
  · exact through127 hb small e factor
  obtain ⟨k,r,eq,odd⟩ := General.EarlyExit.split_odd (by omega : 0 < b-1)
  have result := Native.broad (by omega) top eq odd e
  exact (equalResidue_iff hb factor).mpr ((equalResidue_iff hb eq).mp result)

/-- The coalescence criterion at the odd part of b-1. -/
theorem meetThrough256 {b a m e x y : Nat} (hb : 2 ≤ b) (top : b ≤ 256)
    (factor : b-1=2^a*m) (odd : m%2=1) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ i : Nat, 2^i*(x+e)%m=(y+e)%m :=
  (General.exactCycles_iff_power odd).mp (through256 hb top e factor) x y hx hy

end Classification
