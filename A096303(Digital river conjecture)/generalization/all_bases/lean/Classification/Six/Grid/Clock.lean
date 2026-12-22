import Classification.Six.Grid.Defs

namespace Classification.Six.Grid

open Cell
open Octal.Grid (span join contained)
open Octal.Cell (total constantScale)

variable {p : Nat}

theorem extraWeight {k : Nat} (hk : 12≤k) (hp : p<6^5) :
    span (wt (5+k)) (p*6^k) (p*6^k+6^(k-12))≤den^17*radixSum^(k-12) := by
  rw [weightWord hp (show 6^(k-12)≤6^k from R.pow_mono (Nat.sub_le k 12))]
  have eq := shortTotal 12 (k-12)
  rw [Nat.add_sub_of_le hk] at eq
  rw [eq,show 17=5+12 from rfl,Nat.pow_add den, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (most hp)

theorem priced {x y k : Nat} (hk : 40≤k) (lt : x<y) (lim : y≤6^5) :
    994*radixSum^k*(den^3*span (wt 5) x y)≤
      1000*span (mass (8+k)) (x*6^k+6^(k-12)) (y*6^k) := by
  have eq (p : Nat) (hp : p≤6^5) : total (wt 8) p=den^3*total (wt 5) p :=
    constantScale (fun _ e => weightLong 3 (Nat.lt_of_lt_of_le e hp))
  have id : span (wt 8) x y=den^3*span (wt 5) x y := by
    rw [span,eq x (by omega),eq y lim,span,Nat.mul_sub]
  rw [← id]
  exact range hk (by decide) lt (by omega)

variable {X T Y Z k i j x y : Nat}

theorem clockCap (hk : 64≤k) (lt : T≤Z) (lim : Z<6^5) :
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

theorem strict (hk : 64≤k) (lt : X<Y) (lim : Y≤6^5)
    (l : T≤Z) (u : Z<6^5) (b : budget X T Y Z) :
    10004*4*span (wt (8+k)) (time k T) (time k Z+slack k) <
    goal*5*span (mass (8+k)) (X*6^k+6^(k-12)) (Y*6^k) := by
  unfold budget at b
  rw [quickCorrect (Nat.le_of_lt u),quickCorrect (Nat.le_trans l (Nat.le_of_lt u)),
    quickCorrect lim,quickCorrect (Nat.le_trans (Nat.le_of_lt lt) lim)] at b
  have w := Nat.mul_lt_mul_of_pos_right b
    (Nat.pow_pos (by decide +kernel : 0<radixSum) (n:=k-9))
  have h := Nat.mul_le_mul_left (407*5) (priced (by omega : 40≤k) lt lim)
  rw [← Nat.mul_assoc _ 1000,Nat.mul_right_comm 407 _ 1000,show 407*1000=goal by decide] at h
  apply Nat.lt_of_lt_of_le _ h
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (10004*4) (clockCap hk l u))
  rw [Nat.mul_assoc (10004*4),Nat.mul_right_comm (407*994*5*radixSum^9),
    Nat.mul_assoc (407*994*5),← Nat.pow_add,show 9+(k-9)=k by omega] at w
  rw [← Nat.mul_assoc (407*5),← Nat.mul_assoc (407*5),Nat.mul_right_comm 407 _ 994]
  exact w

theorem exclude (hk : 64≤k) (lt : X<Y) (lim : Y≤6^5)
    (l : T≤Z) (u : Z<6^5) (b : budget X T Y Z)
    (start : time k T≤i) (stop : j≤time k Z+slack k)
    (low : x≤space k X+slack k) (tag : Tagged 2 3 0 i x)
    (p : Track 3 0 i x j y) : y<space k Y := by
  have edge (d : Nat) : space k d=1296*(d*6^k) := by
    rw [space,show k+4=4+k by omega,Nat.pow_add 6 4,Nat.mul_left_comm d]
  have gap : slack k<1296*6^(k-12) := by
    change 6^(k-9)<6^4*6^(k-12)
    rw [← Nat.pow_add];exact R.powStrict (by omega)
  rw [edge] at low ⊢
  have room : Y*6^k≤6^(8+k) := by
    rw [Nat.pow_add];exact Nat.mul_le_mul_right _ (by omega)
  by_cases top : 1296*(Y*6^k)≤y
  · have cross := Cell.passage Cell.certified (by decide : 3≤4) room
      (show x<1296*(X*6^k+6^(k-12)) by rw [Nat.mul_add];omega)
      (Nat.le_trans stop (Grid.timeLimit hk u)) top tag p
    have larger := Nat.mul_le_mul_left (10004*4) (contained (wt (8+k)) start stop)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans cross larger) (strict hk lt lim l u b))
  omega

end Classification.Six.Grid
