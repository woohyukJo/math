import Classification.OctalCostCheck

namespace Classification.Octal.Cost

/-- The gain is at most w times (25/22)^l. -/
def Pays (l w gain : Nat) := gain*22^l≤w*25^l

variable {w x y z u v l m t d : Nat}

theorem Pays.weaken (h : Pays l w x) (cost : y≤x) (budget : w≤u) : Pays l u y :=
  Nat.le_trans (Nat.mul_le_mul_right _ cost) (Nat.le_trans h (Nat.mul_le_mul_right _ budget))

theorem Pays.scale (h : Pays l w x) (p : Nat) : Pays l (p*w) (p*x) := by
  unfold Pays
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

theorem Pays.length (h : Pays l w x) (more : l≤m) : Pays m w x := by
  have g := Nat.pow_le_pow_left (by decide : 22≤25) (m-l)
  unfold Pays
  rw [← Nat.add_sub_of_le more,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul h g

theorem Pays.chain (h : Pays l w x) (k : Pays m x y) : Pays (l+m) w y := by
  unfold Pays
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm (22^l),← Nat.mul_assoc,← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right _ k) ?_
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ h

theorem Pays.linear (h : Pays 4 w x) : x≤2*w := by
  change x*234256≤w*390625 at h
  omega

theorem powCompare (early : 2≤t) : 625*22^t≤484*25^t := by
  exact Pays.length (show Pays 2 484 625 by unfold Pays;decide) early

/-- Increase the available budget while reserving the first two
    units of the geometric factor. -/
theorem spare (h : (v*484+x*625)*22^t≤x*25^t*484)
    (le : x≤w) (early : 2≤t) : (v*484+w*625)*22^t≤w*25^t*484 := by
  have add := Nat.mul_le_mul_left (w-x) (powCompare early)
  have sum := Nat.add_le_add h add
  rw [← Nat.mul_assoc (w-x),← Nat.add_mul,Nat.add_assoc,← Nat.add_mul x,
    Nat.add_sub_of_le le,Nat.mul_comm 484 (25^t),← Nat.mul_assoc (w-x),← Nat.add_mul,
    ← Nat.add_mul,Nat.add_sub_of_le le] at sum
  exact sum

theorem reserve (eq : z*484=x*625) (h : Pays t x (v+z)) :
    (v*484+x*625)*22^t≤x*25^t*484 := by
  rw [← eq,← Nat.add_mul,Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ h

theorem blend (left : Pays (d+2) w u) (room : Pays d w x)
    (eq : z*484=x*625) (right : Pays t x (v+z)) (early : 2≤t) :
    Pays (d+t) w (u+v) := by
  have e : (22^d*z)*484=(22^d*x)*625 := by
    rw [Nat.mul_assoc,eq,← Nat.mul_assoc]
  have b : 22^d*x≤w*25^d := by rw [Nat.mul_comm];exact room
  have scaled := right.scale (22^d)
  rw [Nat.mul_add] at scaled
  have s := spare (reserve e scaled) b early
  unfold Pays at left ⊢
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc] at left
  have h := Nat.add_le_add_left left ((22^d*v)*484)
  rw [← Nat.add_mul,Nat.mul_comm (22^d) v,← Nat.add_mul,Nat.add_comm v u] at h
  rw [Nat.mul_comm (22^d) v] at s
  have f := Nat.le_trans (Nat.mul_le_mul_right (22^t) h) s
  rw [Nat.mul_right_comm _ 484, Nat.mul_assoc (u+v),Nat.mul_assoc w,← Nat.pow_add,← Nat.pow_add] at f
  exact Nat.le_of_mul_le_mul_right f (by decide)

end Classification.Octal.Cost
