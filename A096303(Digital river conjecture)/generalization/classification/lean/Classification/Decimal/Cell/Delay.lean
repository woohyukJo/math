import Classification.Decimal.Cell.Passage
import Classification.Decimal.Cell.Budget
import Classification.Decimal.Peak

namespace Classification.Decimal.Cell
open Envelope Octal.Grid
open Octal.Cell (total extendTotal)

theorem delayCore {k c : Nat} (data : DataOK) (hk : 4≤k) (hc : c≤5)
    (test : 10004*7^(5-c)*total (wt (4+k)) (101*10^(k+1)) <
      goal*8^(5-c)*span (mass (4+k)) (10^(k-2)) (10^k)) :
    Delay c 0 (10^(k+1)) (10^(4+k)) (101*10^(k+1)) := by
  intro i j x y time low tag path
  have size : 10^k≤10^(4+k) := D.pow_mono (by omega : k≤4+k)
  have big : 10000*10^k=10^(4+k) := by rw [Nat.pow_add]
  have gap : 10^(k+1)<10000*10^(k-2) := by
    change _<10^4*10^(k-2)
    rw [← Nat.pow_add]
    exact D.powStrict (by omega : k+1<4+(k-2))
  have lim : j≤10^(4+k) := by rw [Nat.pow_succ'] at time;omega
  by_cases top : 10^(4+k)≤y
  · have g := passage data hc size (Nat.lt_of_le_of_lt low gap) lim
      (by rw [big];exact top : 10000*10^k≤y) tag path
    have cost := Nat.le_trans (spanTotal (wt (4+k)) i j) (extendTotal _ time)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans g (Nat.mul_le_mul_left _ cost)) test)
  omega

theorem delay {m c : Nat} (data : DataOK) (hm : 8≤m) (hc : 2≤c ∧ c≤4) :
    Delay c 0 (10^(m-3)) (10^m) (101*10^(m-3)) := by
  have t : 4≤m-4 := by omega
  have g : Delay c 0 (10^(m-4+1)) (10^(4+(m-4))) (101*10^(m-4+1)) := by
    apply delayCore data t (by omega)
    rcases (show c=2 ∨ c=3 ∨ c=4 by omega) with rfl|rfl|rfl
    · exact budget t
    · exact budget3 t
    · exact budget4 t
  rw [Nat.add_sub_of_le (by omega : 4≤m),show m-4+1=m-3 by omega] at g
  exact g

end Classification.Decimal.Cell
