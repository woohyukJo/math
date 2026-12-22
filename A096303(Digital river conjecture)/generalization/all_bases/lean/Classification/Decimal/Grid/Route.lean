import Classification.Decimal.Grid.Move
import Classification.Decimal.Front.Quiet

namespace Classification.Decimal.Grid
open Envelope

def first : Rows := [(500,1000,724),(1000,2000,1302),(1100,2200,2123),
  (1200,3000,2343),(2000,10000,4017)]

def last : Rows := [(4100,12200,12130),(6400,15000,14702),
  (7000,16000,15341),(9000,19000,18267),(9606,20001,20001)]

theorem firstOK : verify 4 200 300 2000 10000 first=true := by decide +kernel
theorem lastOK : verify 4 2000 10000 9606 20001 last=true := by decide +kernel

theorem limitFour {k i x : Nat} (hk : 80≤k) (small : x≤pad k 4) (tag : Tagged 4 0 i x) :
    At 4 k i x 9606 20001 := by
  have s : At 4 k i x 0 0 := initial (by rw [space,Nat.zero_mul,Nat.zero_add];exact small)
  have coeff : 2≤4 ∧ 4≤5 := by decide
  have b := move hk coeff tag s (checked startFour)
  exact follow hk coeff tag (follow hk coeff tag b firstOK) lastOK

theorem delayFourCore {k : Nat} (hk : 80≤k) : GateBound.FourDelay (8+k) := by
  intro i j x y timeBound low tag path
  have cap : 10^((8+k)/2)≤pad k 4 := D.pow_mono (by omega : (8+k)/2≤k-(4*4+1))
  have cut : GateBound.late (8+k) 2≤time k 20001 := by
    unfold GateBound.late time
    rw [Nat.add_sub_cancel_left,show k+3=3+k by omega,Nat.pow_add,← Nat.mul_assoc 20001]
    exact Nat.mul_le_mul_right _ (by decide)
  have g := (limitFour hk (Nat.le_trans low cap) tag).2 path (Nat.le_trans timeBound cut)
  have top : 10^(8+k)=10000*10^(k+4) := by
    change _=10^4*10^(k+4)
    rw [← Nat.pow_add,show 4+(k+4)=8+k by omega]
  have : pad k 4<10^(k+4) := D.powStrict (by omega : k-(4*4+1)<k+4)
  unfold space at g;omega

theorem delayFour {h : Nat} (hh : 88≤h) : GateBound.FourDelay h := by
  have g := delayFourCore (by omega : 80≤h-8)
  rw [Nat.add_sub_of_le (by omega : 8≤h)] at g
  exact g

end Classification.Decimal.Grid
