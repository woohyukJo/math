import Classification.Seven.Complete
import Classification.Decimal.Complete
import Classification.OctalComplete

namespace Classification

theorem alignedThroughTen {b : Nat} (hb : 2≤b) (top : b≤10) (e : Nat) :
    EqualResidue b e := by
  have cases : b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun x y hx hy _ _ => base2 e x y hx hy
  · exact fun x y hx hy _ _ => base3 e x y hx hy
  · intro x y hx hy eq _
    apply (base4 e x y hx hy).mpr
    change (x+e)%3=(y+e)%3 at eq
    rw [eq]
  · exact fun x y hx hy _ _ => base5 e x y hx hy
  · exact (equalResidue_iff (a:=0) hb (by decide)).mp (senaryCycles e)
  · exact (equalResidue_iff (a:=1) hb (by decide)).mp (septenaryCycles e)
  · exact (equalResidue_iff (a:=0) hb (by decide)).mp (octal e)
  · exact fun x y hx hy _ _ => base9 e x y hx hy
  · exact (equalResidue_iff (a:=0) hb (by decide)).mp (decimalCycles e)

/-- In particular, taking m to be the odd part gives the conjectured
    classification at every drift for every base from two to ten. -/
theorem throughTen {b a m : Nat} (hb : 2≤b) (top : b≤10) (e : Nat)
    (factor : b-1=2^a*m) : ExactCycles b m e :=
  (equalResidue_iff hb factor).mpr (alignedThroughTen hb top e)

end Classification
