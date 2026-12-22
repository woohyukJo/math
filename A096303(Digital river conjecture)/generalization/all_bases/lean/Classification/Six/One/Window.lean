import Classification.Six.One.Passage
import Classification.Six.One.Budget
import Classification.Six.One.Certified

namespace Classification.Six.One
open Octal.Grid
open Octal.Cell (extendTotal)
open Cell (wt)

/-- Exclusion II for the exact phase-one branch, through the output
    clock P/6 + P/6^6. -/
theorem window {h i j x y : Nat} (hh : 10≤h)
    (small : x<6^(h-6)) (time : j≤6^(h-1)+6^(h-6))
    (tag : Mark 3 i x) (path : Path 3 i x j y) : y<6^h := by
  have size : 6^(h-4)≤6^h := R.pow_mono (Nat.sub_le _ _)
  have big : 1296*6^(h-4)=6^h := by
    change 6^4*_=_
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 4≤h)]
  have gap : 1296*6^(h-10)=6^(h-6) := by
    change 6^4*_=_
    rw [← Nat.pow_add,show 4+(h-10)=h-6 by omega]
  have lim : j≤6^h := by
    have e : 6^h=6*6^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
    have : 6^(h-6)≤6^(h-1) := R.pow_mono (by omega : h-6≤h-1)
    omega
  by_cases top : 6^h≤y
  · rw [← gap] at small
    have g := passage certified (by decide : 3≤4) size small lim
      (by rw [big];exact top : 1296*6^(h-4)≤y) tag (ofPath path)
    have cost := Nat.le_trans (spanTotal (wt h) i j) (extendTotal _ time)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans g (Nat.mul_le_mul_left _ cost)) (budget hh))
  omega

end Classification.Six.One
