import Classification.Six.Cell.Delay

namespace Classification.Six.Grid
open Cell

def space (k X : Nat) := X*6^(k+4)
def time (k T : Nat) := T*6^(k+3)
def slack (k : Nat) := 6^(k-9)

def pad (k : Nat) := 6^(k-10)

def budget (X T Y Z : Nat) :=
  10004*4*((quick 5 Z-quick 5 T)*radixSum^12+den^17) <
    (407*994*5)*radixSum^9*(den^3*(quick 5 Y-quick 5 X))

theorem timeLimit {k Z : Nat} (_hk : 64≤k) (u : Z<6^5) :
    time k Z+slack k≤6^(8+k) := by
  have h := Nat.mul_le_mul_right (6^(k+3)) u
  rw [Nat.succ_mul,← Nat.pow_add,show 5+(k+3)=8+k by omega] at h
  have : 6^(k-9)≤6^(k+3) := R.pow_mono (by omega : k-9≤k+3)
  unfold time slack;omega

end Classification.Six.Grid
