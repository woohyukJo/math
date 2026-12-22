import Classification.Quartic.Data
import Classification.OctalNoMiddle

namespace Classification.Octal.Quartic

def price (h s : Nat) := 13^s*14^(7*h-s)
def wt (h x : Nat) := price h (O.s x)

variable {h i A k u v p l : Nat}

theorem exchange (hu : u≤7*h) (hv : v≤7*h) (eq : u+p=v+k) :
    price h u*(13^p*14^k)=price h v*(13^k*14^p) := by
  have id (x y z : Nat) :
      price h x*(13^y*14^z)=13^(x+y)*14^(7*h-x+z) := by
    rw [price,Nat.pow_add,Nat.pow_add]
    simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  rw [id,id,eq,show 7*h-u+k=7*h-v+p by omega]

private theorem checkRates : (List.range 142).all (fun k =>
    decide (half k*14^45*13^k≤5000*13^45*14^k) &&
    decide (128≤k → goal≤half k))=true := by decide +kernel

theorem costSpec (hk : k<142) :
    half k*14^45*13^k≤5000*13^45*14^k ∧ (128≤k → goal≤half k) := by
  have t := List.all_eq_true.mp checkRates k (List.mem_range.mpr hk)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using t

/-- k represents the effective single-step coefficient plus 41.
    All comparisons use the same integer denominator. -/
theorem charge (hk : k<142) (hi : O.s i≤7*h) (hA : O.s A≤7*h)
    (eq : O.s A+45=O.s i+k) : half k*wt h A≤5000*wt h i := by
  have step := exchange hA hi eq
  have t := (costSpec hk).1
  have g := Nat.mul_le_mul_left (price h (O.s A)) t
  rw [Nat.mul_assoc (half k),Nat.mul_left_comm _ (half k),Nat.mul_assoc 5000,
    Nat.mul_left_comm _ 5000,step] at g
  rw [Nat.mul_comm (14^45),← Nat.mul_assoc (half k),← Nat.mul_assoc 5000] at g
  exact Nat.le_of_mul_le_mul_right g
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem smaller (le : u≤v) (hi : v≤7*h) : price h v≤price h u := by
  have e := exchange hi (Nat.le_trans le hi) (by omega : v+0=u+(v-u))
  simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at e
  have g := Nat.mul_le_mul_left (price h u) (Nat.pow_le_pow_left (by decide : 13≤14) (v-u))
  rw [← e] at g
  exact Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))

theorem ratio (hi : u+l≤7*h) :
    price h (u+l)*14^l=price h u*13^l := by
  have g := exchange hi (show u≤7*h by omega) (show u+l+0=u+l by omega)
  simpa only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] using g

theorem ratioBound {M N : Nat} (hi : O.s A≤7*h) (gap : O.s i+l≤O.s A)
    (test : M*13^l≤N*14^l) : M*wt h A≤N*wt h i := by
  have g := Nat.mul_le_mul_left M (smaller gap hi)
  have r := ratio (Nat.le_trans gap hi)
  have t := Nat.mul_le_mul_left (price h (O.s i)) test
  unfold wt
  apply Nat.le_trans g
  suffices q : M*price h (O.s i+l)*14^l≤N*price h (O.s i)*14^l from
    Nat.le_of_mul_le_mul_right q (Nat.pow_pos (by decide))
  rw [Nat.mul_assoc M,r,Nat.mul_assoc N]
  rw [Nat.mul_left_comm _ M,Nat.mul_left_comm _ N] at t
  exact t

theorem expensive (hi : O.s A≤7*h) (gap : O.s i+83≤O.s A) :
    goal*wt h A≤5000*wt h i :=
  ratioBound hi gap (by decide +kernel)

theorem skipRate (hi : O.s A≤7*h) (gap : O.s i+192+10*l≤O.s A) :
    2^l*(goal*wt h A)≤2*wt h i := by
  rw [← Nat.mul_assoc]
  apply ratioBound hi (show O.s i+(192+10*l)≤O.s A by omega)
  have step := Nat.pow_le_pow_left (by decide : 2*13^10≤14^10) l
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at step
  have g := Nat.mul_le_mul (show goal*13^192≤2*14^192 by decide +kernel) step
  rw [Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at g ⊢
  exact g

end Classification.Octal.Quartic
