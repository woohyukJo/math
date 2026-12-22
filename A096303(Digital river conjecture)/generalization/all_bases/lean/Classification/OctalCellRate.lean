import Classification.OctalCellAccount

namespace Classification.Octal.Cell

def price (h s : Nat) := 5^s*6^(7*h-s)
def wt (h x : Nat) := price h (O.s x)

variable {h i a A k u v p l : Nat}

theorem exchange (hu : u≤7*h) (hv : v≤7*h) (eq : u+p=v+k) :
    price h u*(5^p*6^k)=price h v*(5^k*6^p) := by
  have id (x y z : Nat) :
      price h x*(5^y*6^z)=5^(x+y)*6^(7*h-x+z) := by
    rw [price,Nat.pow_add,Nat.pow_add]
    simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  rw [id,id,eq,show 7*h-u+k=7*h-v+p by omega]

/-- k represents the effective single-step coefficient plus 41.
    All comparisons use the same integer denominator. -/
theorem charge (ha : a=1 ∨ a=2) (hk : k<88) (hi : O.s i≤7*h) (hA : O.s A≤7*h)
    (e : O.s A+(a+42)=O.s i+k) : half a k*wt h A≤5000*wt h i := by
  have eq := exchange hA hi e
  have t := (costSpec ha hk).1
  have g := Nat.mul_le_mul_left (price h (O.s A)) t
  rw [Nat.mul_assoc (half a k),Nat.mul_left_comm _ (half a k),Nat.mul_assoc 5000,
    Nat.mul_left_comm _ 5000,eq] at g
  rw [Nat.mul_comm (6^(a+42)),← Nat.mul_assoc (half a k),← Nat.mul_assoc 5000] at g
  exact Nat.le_of_mul_le_mul_right g
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem smaller (le : u≤v) (hi : v≤7*h) : price h v≤price h u := by
  have e := exchange hi (Nat.le_trans le hi) (by omega : v+0=u+(v-u))
  simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at e
  have g := Nat.mul_le_mul_left (price h u) (Nat.pow_le_pow_left (by decide : 5≤6) (v-u))
  rw [← e] at g
  exact Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))

theorem ratio (hi : u+l≤7*h) :
    price h (u+l)*6^l=price h u*5^l := by
  have g := exchange hi (show u≤7*h by omega) (show u+l+0=u+l by omega)
  simpa only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] using g

theorem ratioBound {M N : Nat} (hi : O.s A≤7*h) (gap : O.s i+l≤O.s A)
    (test : M*5^l≤N*6^l) : M*wt h A≤N*wt h i := by
  have g := Nat.mul_le_mul_left M (smaller gap hi)
  have r := ratio (Nat.le_trans gap hi)
  have t := Nat.mul_le_mul_left (price h (O.s i)) test
  unfold wt
  apply Nat.le_trans g
  suffices q : M*price h (O.s i+l)*6^l≤N*price h (O.s i)*6^l from
    Nat.le_of_mul_le_mul_right q (Nat.pow_pos (by decide))
  rw [Nat.mul_assoc M,r,Nat.mul_assoc N]
  rw [Nat.mul_left_comm _ M,Nat.mul_left_comm _ N] at t
  exact t

theorem expensive (hi : O.s A≤7*h) (gap : O.s i+30≤O.s A) :
    goal*wt h A≤5000*wt h i :=
  ratioBound hi gap (by decide +kernel)

theorem skipRate (hi : O.s A≤7*h) (gap : O.s i+64+4*l≤O.s A) :
    2^l*(goal*wt h A)≤10*wt h i := by
  rw [← Nat.mul_assoc]
  apply ratioBound hi (show O.s i+(64+4*l)≤O.s A by omega)
  have step := Nat.pow_le_pow_left (by decide : 2*5^4≤6^4) l
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at step
  have g := Nat.mul_le_mul (show goal*5^64≤10*6^64 by decide +kernel) step
  rw [Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at g ⊢
  exact g

end Classification.Octal.Cell
