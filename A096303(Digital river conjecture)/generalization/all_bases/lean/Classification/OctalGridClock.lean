import Classification.OctalGridMass
namespace Classification.Octal.Grid
open Cell Envelope

/-- A spatial unit is eight clock units. The slack is one part in
    8^12 of a clock unit. -/
def space (k X : Nat) := X*8^(k+4)
def time (k T : Nat) := T*8^(k+3)
def slack (k : Nat) := 8^(k-9)

def budget (X T Y Z : Nat) :=
  10020*((quick 5 Z-quick 5 T)*radixSum^12+den^17) <
    989000*radixSum^9*(den^3*(quick 5 Y-quick 5 X))

variable {X T Y Z k a i j x y : Nat}

theorem clockCap (hk : 64≤k) (lt : T≤Z) (lim : Z<8^5) :
    span (wt (8+k)) (time k T) (time k Z+slack k)≤
    (span (wt 5) T Z*radixSum^12+den^17)*radixSum^(k-9) := by
  have u : time k T≤time k Z := Nat.mul_le_mul_right _ lt
  rw [join _ u (Nat.le_add_right _ _)]
  have g := extraWeight (k:=k+3) (by omega) lim
  have e := spanScale (k+3) lt (Nat.le_of_lt lim)
  rw [show 5+(k+3)=8+k by omega,show k+3-12=k-9 by omega] at g
  rw [show 5+(k+3)=8+k by omega] at e
  unfold time slack
  rw [e,Nat.add_mul, Nat.mul_assoc (span _ _ _),← Nat.pow_add,show 12+(k-9)=k+3 by omega]
  exact Nat.add_le_add_left g _

theorem strict (hk : 64≤k) (lt : X<Y) (lim : Y≤8^5)
    (l : T≤Z) (u : Z<8^5) (b : budget X T Y Z) :
    10020*span (wt (8+k)) (time k T) (time k Z+slack k) <
    goal*span (mass (8+k)) (X*8^k+8^(k-12)) (Y*8^k) := by
  unfold budget at b
  rw [quickCorrect (Nat.le_of_lt u),quickCorrect (Nat.le_trans l (Nat.le_of_lt u)),
    quickCorrect lim,quickCorrect (Nat.le_trans (Nat.le_of_lt lt) lim)] at b
  have w := Nat.mul_lt_mul_of_pos_right b
    (Nat.pow_pos (by decide +kernel : 0<radixSum) (n:=k-9))
  have h := Nat.mul_le_mul_left 1000 (priced (by omega : 40≤k) lt lim)
  have e : 1000*1000=goal := by decide
  rw [← Nat.mul_assoc 1000 1000,e] at h
  apply Nat.lt_of_lt_of_le _ h
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 10020 (clockCap hk l u))
  rw [Nat.mul_assoc 10020, Nat.mul_right_comm (989000*_),Nat.mul_assoc 989000,
    ← Nat.pow_add,show 9+(k-9)=k by omega] at w
  rw [← Nat.mul_assoc 1000,← Nat.mul_assoc 1000,show 1000*989=989000 by decide]
  exact w

theorem timeLimit (_hk : 64≤k) (u : Z<8^5) : time k Z+slack k≤8^(8+k) := by
  have g := Nat.mul_le_mul_right (8^(k+3)) (show Z+1≤8^5 from u)
  rw [Nat.succ_mul Z,← Nat.pow_add,show 5+(k+3)=8+k by omega] at g
  have : 8^(k-9)≤8^(k+3) := O.pow_mono (by omega : k-9≤k+3)
  unfold time slack;omega

theorem exclude (ha : a=1 ∨ a=2) (hk : 64≤k) (lt : X<Y) (lim : Y≤8^5)
    (l : T≤Z) (u : Z<8^5) (b : budget X T Y Z)
    (start : time k T≤i) (stop : j≤time k Z+slack k)
    (low : x≤space k X+slack k) (tag : Tagged a (a+1) 0 i x)
    (p : Track (a+1) 0 i x j y) : y<space k Y := by
  have edge (d : Nat) : space k d=4096*(d*8^k) := by
    rw [space,show k+4=4+k by omega,Nat.pow_add 8 4,Nat.mul_left_comm d]
  have gap : slack k<4096*8^(k-12) := by
    change 8^(k-9)<8^4*8^(k-12)
    rw [← Nat.pow_add];exact O.powStrict (by omega)
  rw [edge] at low ⊢
  have room : Y*8^k≤8^(8+k) := by
    rw [Nat.pow_add];exact Nat.mul_le_mul_right _ (by omega)
  by_cases top : 4096*(Y*8^k)≤y
  · have cross := Grid.passage ha room
      (show x<4096*(X*8^k+8^(k-12)) by rw [Nat.mul_add];omega)
      (Nat.le_trans stop (timeLimit hk u)) top tag p
    have larger := Nat.mul_le_mul_left 10020 (contained (wt (8+k)) start stop)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans cross larger) (strict hk lt lim l u b))
  omega

end Classification.Octal.Grid
