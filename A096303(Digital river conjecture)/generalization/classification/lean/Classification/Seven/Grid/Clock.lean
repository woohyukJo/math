import Classification.Seven.Grid.Defs

namespace Classification.Seven.Grid

open Cell
open Octal.Grid (span join contained)
open Octal.Cell (total constantScale)

variable {p : Nat}

theorem extraWeight {k : Nat} (hk : 12≤k) (hp : p<7^6) :
    span (wt (6+k)) (p*7^k) (p*7^k+7^(k-12))≤den^18*radixSum^(k-12) := by
  rw [weightWord hp (show 7^(k-12)≤7^k from R.pow_mono (Nat.sub_le k 12))]
  have eq := shortTotal 12 (k-12)
  rw [Nat.add_sub_of_le hk] at eq
  rw [eq,show 18=6+12 from rfl,Nat.pow_add den, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (most hp)

theorem priced {x y k : Nat} (hk : 40≤k) (lt : x<y) (lim : y≤7^6) :
    994*radixSum^k*(den^3*span (wt 6) x y)≤
      1000*span (mass (9+k)) (x*7^k+7^(k-12)) (y*7^k) := by
  have eq (p : Nat) (hp : p≤7^6) : total (wt 8) p=den^2*total (wt 6) p :=
    constantScale (fun _ e => weightLong 2 (Nat.lt_of_lt_of_le e hp))
  have id : span (wt 8) x y=den^2*span (wt 6) x y := by
    rw [span,eq x (by omega),eq y lim,span,Nat.mul_sub]
  have room : y*7^k≤7^(8+k) := by
    rw [Nat.pow_add];exact Nat.mul_le_mul_right _ (by omega)
  have scale (t : Nat) (ht : t≤7^(8+k)) :
      total (mass (9+k)) t=den*total (mass (8+k)) t := by
    rw [show 9+k=1+(8+k) by omega]
    have f := constantScale (fun _ e => massLong 1 (Nat.lt_of_lt_of_le e ht))
    rw [Nat.pow_one] at f
    exact f
  have before : x*7^k+7^(k-12)≤7^(8+k) := by
    have a := Nat.mul_le_mul_right (7^k) (by omega : x+1≤y)
    rw [Nat.succ_mul] at a
    have : 7^(k-12)≤7^k := R.pow_mono (Nat.sub_le _ _)
    omega
  have scaled : span (mass (9+k)) (x*7^k+7^(k-12)) (y*7^k)=
      den*span (mass (8+k)) (x*7^k+7^(k-12)) (y*7^k) := by
    rw [span,scale _ room,scale _ before,span,Nat.mul_sub]
  have r := range hk (by decide : 8≤8) lt (by omega)
  rw [scaled,Nat.mul_left_comm 1000 den,show den^3=den*den^2 from Nat.pow_succ',
    Nat.mul_assoc den,← id,Nat.mul_left_comm (994*radixSum^k) den]
  exact Nat.mul_le_mul_left _ r

variable {X T Y Z k i j x y : Nat}

theorem clockCap (hk : 64≤k) (lt : T≤Z) (lim : Z<7^6) :
    span (wt (9+k)) (time k T) (time k Z+slack k)≤
    (span (wt 6) T Z*radixSum^12+den^18)*radixSum^(k-9) := by
  have u : time k T≤time k Z := Nat.mul_le_mul_right _ lt
  rw [join _ u (Nat.le_add_right _ _)]
  have g := extraWeight (k:=k+3) (by omega) lim
  have e := spanScale (k+3) lt (Nat.le_of_lt lim)
  rw [show 6+(k+3)=9+k by omega,show k+3-12=k-9 by omega] at g
  rw [show 6+(k+3)=9+k by omega] at e
  unfold time slack
  rw [e,Nat.add_mul, Nat.mul_assoc (span _ _ _),← Nat.pow_add,show 12+(k-9)=k+3 by omega]
  exact Nat.add_le_add_left g _

theorem strict (hk : 64≤k) (lt : X<Y) (lim : Y≤7^6)
    (l : T≤Z) (u : Z<7^6) (b : budget X T Y Z) :
    10004*7^(3-3)*span (wt (9+k)) (time k T) (time k Z+slack k) <
    goal*8^(3-3)*span (mass (9+k)) (X*7^k+7^(k-12)) (Y*7^k) := by
  unfold budget at b
  rw [quickCorrect (Nat.le_of_lt u),quickCorrect (Nat.le_trans l (Nat.le_of_lt u)),
    quickCorrect lim,quickCorrect (Nat.le_trans (Nat.le_of_lt lt) lim)] at b
  have w := Nat.mul_lt_mul_of_pos_right b
    (Nat.pow_pos (by decide +kernel : 0<radixSum) (n:=k-9))
  have h := Nat.mul_le_mul_left (1215*8^(3-3)) (priced (by omega : 40≤k) lt lim)
  rw [← Nat.mul_assoc _ 1000,Nat.mul_right_comm 1215 _ 1000,show 1215*1000=goal by decide] at h
  apply Nat.lt_of_lt_of_le _ h
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (10004*7^(3-3)) (clockCap hk l u))
  rw [Nat.mul_assoc (10004*7^(3-3)),Nat.mul_right_comm (1215*994*8^(3-3)*radixSum^9),
    Nat.mul_assoc (1215*994*8^(3-3)),← Nat.pow_add,show 9+(k-9)=k by omega] at w
  rw [← Nat.mul_assoc (1215*8^(3-3)),← Nat.mul_assoc (1215*8^(3-3)),Nat.mul_right_comm 1215 _ 994]
  exact w

theorem exclude (hk : 64≤k) (lt : X<Y) (lim : Y≤7^6)
    (l : T≤Z) (u : Z<7^6) (b : budget X T Y Z)
    (start : time k T≤i) (stop : j≤time k Z+slack k)
    (low : x≤space k X+slack k) (tag : Tagged 3 0 i x)
    (p : Track 3 0 i x j y) : y<space k Y := by
  have edge (d : Nat) : space k d=2401*(d*7^k) := by
    rw [space,show k+4=4+k by omega,Nat.pow_add 7 4,Nat.mul_left_comm d]
  have gap : slack k<2401*7^(k-12) := by
    change 7^(k-9)<7^4*7^(k-12)
    rw [← Nat.pow_add];exact R.powStrict (by omega)
  rw [edge] at low ⊢
  have room : Y*7^k≤7^(9+k) := by
    rw [Nat.pow_add];exact Nat.mul_le_mul_right _ (by omega)
  by_cases top : 2401*(Y*7^k)≤y
  · have cross := Cell.passage Cell.certified (by decide : 3≤3) room
      (show x<2401*(X*7^k+7^(k-12)) by rw [Nat.mul_add];omega)
      (Nat.le_trans stop (Grid.timeLimit hk u)) top tag p
    have larger := Nat.mul_le_mul_left (10004*7^(3-3)) (contained (wt (9+k)) start stop)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans cross larger) (strict hk lt lim l u b))
  omega

end Classification.Seven.Grid
