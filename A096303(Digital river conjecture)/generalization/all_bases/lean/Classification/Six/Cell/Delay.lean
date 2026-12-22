import Classification.Six.Cell.Passage
import Classification.Six.Cell.Budget
import Classification.Six.Cell.Certified

namespace Classification.Six.Cell
open Octal.Grid
open Octal.Cell (extendTotal)

/-- A clock budget for all label-two upper paths at coefficient four. -/
theorem early {k i j x y : Nat} (hk : 4≤k) (small : x<6^(k+1))
    (time : j≤19*6^(k+1)) (tag : Tagged 2 4 0 i x) (path : Track 4 0 i x j y) :
    y<6^(4+k) := by
  have size : 6^k≤6^(4+k) := R.pow_mono (by omega : k≤4+k)
  have big : 1296*6^k=6^(4+k) := by rw [Nat.pow_add]
  have gap : 6^(k+1)=1296*6^(k-3) := by
    change _=6^4*6^(k-3)
    rw [← Nat.pow_add,show 4+(k-3)=k+1 by omega]
  have lim : j≤6^(4+k) := by rw [Nat.pow_succ'] at time;omega
  by_cases top : 6^(4+k)≤y
  · rw [gap] at small
    have g := passage certified (by decide : 4≤4) size small lim
      (by rw [big];exact top : 1296*6^k≤y) tag path
    have cost := Nat.le_trans (spanTotal (wt (4+k)) i j) (extendTotal _ time)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans g (Nat.mul_le_mul_left _ cost)) (budget hk))
  omega

end Classification.Six.Cell
