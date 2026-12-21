import Classification.Seven.Cell.Passage
import Classification.Seven.Cell.Budget
import Classification.Seven.Cell.Certified

namespace Classification.Seven.Cell
open Octal.Grid
open Octal.Cell (extendTotal)

/-- A clock budget for both phases at coefficient one. -/
theorem early {k i j x y : Nat} (hk : 3≤k) (small : x<7^(k+1))
    (time : j≤50*7^(k+1)) (tag : Tagged 1 0 i x) (path : Track 1 0 i x j y) :
    y<7^(4+k) := by
  have size : 7^k≤7^(4+k) := R.pow_mono (by omega : k≤4+k)
  have big : 2401*7^k=7^(4+k) := by rw [Nat.pow_add]
  have gap : 7^(k+1)=2401*7^(k-3) := by
    change _=7^4*7^(k-3)
    rw [← Nat.pow_add,show 4+(k-3)=k+1 by omega]
  have lim : j≤7^(4+k) := by rw [Nat.pow_succ'] at time;omega
  by_cases top : 7^(4+k)≤y
  · rw [gap] at small
    have g := passage certified (by decide : 1≤3) size small lim
      (by rw [big];exact top : 2401*7^k≤y) tag path
    have cost := Nat.le_trans (spanTotal (wt (4+k)) i j) (extendTotal _ time)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans g (Nat.mul_le_mul_left _ cost)) (budget hk))
  omega

end Classification.Seven.Cell
