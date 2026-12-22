import Classification.Seven.Cell.Delay

namespace Classification.Seven.Grid
open Cell

def space (k X : Nat) := X*7^(k+4)
def time (k T : Nat) := T*7^(k+3)
def slack (k : Nat) := 7^(k-9)

def pad (k : Nat) := 7^(k-10)

def budget (X T Y Z : Nat) :=
  10004*7^(3-3)*((quick 6 Z-quick 6 T)*radixSum^12+den^18) <
    (1215*994*8^(3-3))*radixSum^9*(den^3*(quick 6 Y-quick 6 X))

theorem timeLimit {k Z : Nat} (_hk : 64≤k) (u : Z<7^6) :
    time k Z+slack k≤7^(9+k) := by
  have h := Nat.mul_le_mul_right (7^(k+3)) u
  rw [Nat.succ_mul,← Nat.pow_add,show 6+(k+3)=9+k by omega] at h
  have : 7^(k-9)≤7^(k+3) := R.pow_mono (by omega : k-9≤k+3)
  unfold time slack;omega

end Classification.Seven.Grid
