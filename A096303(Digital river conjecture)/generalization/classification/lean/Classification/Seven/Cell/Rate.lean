import Classification.Seven.Cell.Data
import Classification.Seven.Defs

namespace Classification.Seven.Cell

def price (h s : Nat) := 7^s*8^(6*h-s)
def wt (h x : Nat) := price h (R.s x)

def unit (h c A : Nat) := 8^(3-c)*wt h A
def clk (h c i : Nat) := 7^(3-c)*wt h i

variable {h i A k u v p l c : Nat}

theorem exchange (hu : u≤6*h) (hv : v≤6*h) (eq : u+p=v+k) :
    price h u*(7^p*8^k)=price h v*(7^k*8^p) := by
  have id (x y z : Nat) :
      price h x*(7^y*8^z)=7^(x+y)*8^(6*h-x+z) := by
    rw [price,Nat.pow_add,Nat.pow_add]
    simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  rw [id,id,eq,show 6*h-u+k=6*h-v+p by omega]

theorem smaller (le : u≤v) (hi : v≤6*h) : price h v≤price h u := by
  have e := exchange hi (Nat.le_trans le hi) (by omega : v+0=u+(v-u))
  simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at e
  have g := Nat.mul_le_mul_left (price h u) (Nat.pow_le_pow_left (by decide : 7≤8) (v-u))
  rw [← e] at g
  exact Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))

theorem ratio (hi : u+l≤6*h) :
    price h (u+l)*8^l=price h u*7^l := by
  have g := exchange hi (show u≤6*h by omega) (show u+l+0=u+l by omega)
  simpa only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] using g

/-- Moving the coefficient from c to three shifts the exponent on the
    clock side by 3-c. -/
private theorem shifted {d : Nat} (hu : u≤6*h) (hv : v≤6*h) (eq : u+p=v+d+k) :
    (8^d*price h u)*(7^p*8^k)=(7^d*price h v)*(7^k*8^p) := by
  have e := exchange hu hv (show u+p=v+(d+k) by omega)
  rw [Nat.pow_add,Nat.pow_add] at e
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at e ⊢
  exact e

private theorem checkRates : (List.range 104).all (fun k =>
    decide (half k*8^50*7^k≤5000*7^50*8^k) &&
    decide (92≤k → goal≤half k))=true := by decide +kernel

theorem costSpec (hk : k<104) :
    half k*8^50*7^k≤5000*7^50*8^k ∧ (92≤k → goal≤half k) := by
  have t := List.all_eq_true.mp checkRates k (List.mem_range.mpr hk)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using t

/-- k represents the effective single-step coefficient plus 47.
    All comparisons use the same integer denominator. -/
theorem charge (hc : c≤3) (hk : k<104) (hi : R.s i≤6*h) (hA : R.s A≤6*h)
    (eq : R.s A+c+47=R.s i+k) : half k*unit h c A≤5000*clk h c i := by
  have step := shifted hA hi (show R.s A+50=R.s i+(3-c)+k by omega)
  have t := (costSpec hk).1
  have g := Nat.mul_le_mul_left (8^(3-c)*price h (R.s A)) t
  rw [Nat.mul_assoc (half k),Nat.mul_left_comm _ (half k),Nat.mul_assoc 5000,
    Nat.mul_left_comm _ 5000,step] at g
  rw [Nat.mul_comm (8^50),← Nat.mul_assoc (half k),← Nat.mul_assoc 5000] at g
  exact Nat.le_of_mul_le_mul_right g
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem ratioBound {M N : Nat} (hi : R.s A≤6*h) (gap : R.s i+(3-c)+l≤R.s A)
    (test : M*7^l≤N*8^l) : M*unit h c A≤N*clk h c i := by
  have g := Nat.mul_le_mul_left M (Nat.mul_le_mul_left (8^(3-c)) (smaller gap hi))
  have r := shifted (Nat.le_trans gap hi) (show R.s i≤6*h by omega)
    (show R.s i+(3-c)+l+0=R.s i+(3-c)+l by omega)
  simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at r
  have t := Nat.mul_le_mul_left (7^(3-c)*price h (R.s i)) test
  apply Nat.le_trans g
  suffices q : M*(8^(3-c)*price h (R.s i+(3-c)+l))*8^l≤N*(7^(3-c)*price h (R.s i))*8^l from
    Nat.le_of_mul_le_mul_right q (Nat.pow_pos (by decide))
  rw [Nat.mul_assoc M,r,Nat.mul_assoc N]
  rw [Nat.mul_left_comm _ M,Nat.mul_left_comm _ N] at t
  exact t

theorem expensive (hc : c≤3) (hi : R.s A≤6*h) (gap : R.s i+45≤R.s A+c) :
    goal*unit h c A≤5000*clk h c i :=
  ratioBound hi (show R.s i+(3-c)+42≤R.s A by omega) (by decide +kernel)

theorem skipRate (hc : c≤3) (hi : R.s A≤6*h) (gap : R.s i+192+10*l≤R.s A) :
    2^l*(goal*unit h c A)≤2*clk h c i := by
  rw [← Nat.mul_assoc]
  apply ratioBound hi (show R.s i+(3-c)+(189+10*l)≤R.s A by omega)
  have step := Nat.pow_le_pow_left (by decide : 2*7^10≤8^10) l
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at step
  have g := Nat.mul_le_mul (show goal*7^189≤2*8^189 by decide +kernel) step
  rw [Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at g ⊢
  exact g

end Classification.Seven.Cell
