import Classification.Six.Cell.Weight

namespace Classification.Six.Cell
open Octal.Grid
open Octal.Cell (total)

/-- Split off the four clock digits and charge the omitted initial
    interval at its full weight. Both costs scale by the same power
    of the digit weight sum as the lower bound for the good cells. -/
private theorem budgetCore {k a b : Nat} (hk : 4≤k)
    (test : 1000*(10004*a*(quick 4 114*radixSum^3))+goal*b*(1000*den^7) <
      goal*b*(994*(den^4*radixSum^3))) :
    10004*a*total (wt (4+k)) (19*6^(k+1)) <
      goal*b*span (mass (4+k)) (6^(k-3)) (6^k) := by
  have clock : total (wt (4+k)) (19*6^(k+1))=quick 4 114*radixSum^k := by
    rw [Nat.pow_succ',← Nat.mul_assoc,weightScale k (by decide),quickCorrect (by decide)]
  have lost : total (mass (4+k)) (6^(k-3))≤den^7*radixSum^(k-3) := by
    rw [← shortTotal,show 7+(k-3)=4+k by omega]
    apply Octal.Cell.mono
    intro i _
    unfold mass
    split <;> omega
  have scale := Nat.mul_lt_mul_of_pos_right test
    (show 0<radixSum^(k-3) from Nat.pow_pos (by decide))
  rw [Nat.add_mul] at scale
  simp only [Nat.mul_assoc _ _ (radixSum^(k-3)),← Nat.pow_add,
    Nat.add_sub_of_le (show 3≤k by omega)] at scale
  have upper := Nat.mul_le_mul_left (goal*b) (Nat.mul_le_mul_left 1000 lost)
  have lower := Nat.mul_le_mul_left (goal*b) (goodBound hk 4)
  rw [Nat.mul_left_comm (goal*b) 1000] at lower
  rw [Nat.mul_left_comm (goal*b) 1000 (total _ _)] at upper
  rw [clock,span,Nat.mul_sub]
  omega

theorem budget {k : Nat} (hk : 4≤k) :
    10004*4^(4-4)*total (wt (4+k)) (19*6^(k+1)) <
      goal*5^(4-4)*span (mass (4+k)) (6^(k-3)) (6^k) :=
  budgetCore hk (by decide +kernel)

end Classification.Six.Cell
