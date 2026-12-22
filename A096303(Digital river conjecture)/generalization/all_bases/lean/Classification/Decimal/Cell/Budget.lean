import Classification.Decimal.Cell.Weight

namespace Classification.Decimal.Cell
open Octal.Grid
open Octal.Cell (total)

/-- Split off the four clock digits and charge the omitted initial
    interval at its full weight. Both costs scale by the same power
    of the digit weight sum as the lower bound for the good cells. -/
private theorem budgetCore {k a b : Nat} (hk : 4≤k)
    (test : 1000*(10004*a*(quick 4 1010*radixSum^2))+goal*b*(1000*den^6) <
      goal*b*(999*(den^4*radixSum^2))) :
    10004*a*total (wt (4+k)) (101*10^(k+1)) <
      goal*b*span (mass (4+k)) (10^(k-2)) (10^k) := by
  have clock : total (wt (4+k)) (101*10^(k+1))=quick 4 1010*radixSum^k := by
    rw [Nat.pow_succ',← Nat.mul_assoc,weightScale k (by decide),quickCorrect (by decide)]
  have lost : total (mass (4+k)) (10^(k-2))≤den^6*radixSum^(k-2) := by
    rw [← shortTotal,show 6+(k-2)=4+k by omega]
    apply Octal.Cell.mono
    intro i _
    unfold mass
    split <;> omega
  have scale := Nat.mul_lt_mul_of_pos_right test
    (show 0<radixSum^(k-2) from Nat.pow_pos (by decide))
  rw [Nat.add_mul] at scale
  simp only [Nat.mul_assoc _ _ (radixSum^(k-2)),← Nat.pow_add,
    Nat.add_sub_of_le (show 2≤k by omega)] at scale
  have upper := Nat.mul_le_mul_left (goal*b) (Nat.mul_le_mul_left 1000 lost)
  have lower := Nat.mul_le_mul_left (goal*b) (goodBound hk 4)
  rw [Nat.mul_left_comm (goal*b) 1000] at lower
  rw [Nat.mul_left_comm (goal*b) 1000 (total _ _)] at upper
  rw [clock,span,Nat.mul_sub]
  omega

theorem budget {k : Nat} (hk : 4≤k) :
    10004*7^3*total (wt (4+k)) (101*10^(k+1)) <
      goal*8^3*span (mass (4+k)) (10^(k-2)) (10^k) :=
  budgetCore hk (by decide +kernel)

theorem budget3 {k : Nat} (hk : 4≤k) :
    10004*7^2*total (wt (4+k)) (101*10^(k+1)) <
      goal*8^2*span (mass (4+k)) (10^(k-2)) (10^k) :=
  budgetCore hk (by decide +kernel)

theorem budget4 {k : Nat} (hk : 4≤k) :
    10004*7*total (wt (4+k)) (101*10^(k+1)) <
      goal*8*span (mass (4+k)) (10^(k-2)) (10^k) :=
  budgetCore hk (by decide +kernel)

end Classification.Decimal.Cell
