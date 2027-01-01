import Classification.General.WideReversePath
import Classification.General.WideReverseDigit

/-! Upper estimate from the starting allowance and the clock mass,
and lower estimate from the number of rows passed. The final grid
depth is chosen to use one or two leading digits. -/
namespace Classification.General.WideReverse
open Mass OrderedCharge

variable {b n x h K lo hi p j : Nat} {f : Nat → Nat} {A : Int}

theorem scale (hb : 2 ≤ b) (short : h ≤ b) (n j : Nat) :
    sumLevels (levelMass (weight b) b (n+1+j)) (h*b^n) ≤ h*(G b^n*T b^(1+j)) := by
  have width : h*b^n ≤ b^(n+1) := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ short
  calc
    _ = sumLevels (fun i => levelMass (weight b) b (n+1) i*T b^j) (h*b^n) :=
      sumLevels_congr (fun _ lt =>
        levelMass_scale hb (weight b) (Nat.lt_of_lt_of_le lt width) j)
    _ = W b h*G b^n*T b^j := by rw [sumLevels_mul_right,included hb short]
    _ ≤ h*T b*G b^n*T b^j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (before_upper hb short))
    _ = _ := by rw [Nat.pow_add,Nat.pow_one]; ac_rfl

theorem start (hb : 2 ≤ b) (init : x ≤ K+b) (top : K < p*b^n) (hp : p ≤ b)
    (j : Nat) :
    V b (n+1+j) x ≤ b*(2*(G b^n*T b^(1+j))) := by
  have pos : 0 < b^n := Nat.pow_pos (by omega)
  have wide : x ≤ 2*b^n*b := by
    have left := Nat.mul_le_mul_right (b^n) hp
    have right := Nat.le_mul_of_pos_right b pos
    rw [Nat.mul_assoc 2,Nat.mul_comm (b^n) b]
    omega
  let z := weight b
  have ok : sumLevels (rowWeight z b 4 (n+1+j)) (2*b^n) ≤
      sumLevels (levelMass z b (n+1+j)) (2*b^n) := by
    apply sumLevels_le
    intro i _
    rw [rowWeight]
    split
    · exact adjusted_le hb (valid hb) (by assumption) _
    exact Nat.zero_le _
  unfold V
  apply Nat.le_trans (integral_mono _ _ _ _ _ wide)
  rw [integral_full (by omega : 0 < b)]
  exact Nat.mul_le_mul_left _ (Nat.le_trans ok (scale hb hb n j))

theorem total (hb : 11 ≤ b) (cost : -(↑(b/4 : Nat) : Int) ≤ A)
    (init : f lo ≤ K+b) (span : lo ≤ hi) (clock : hi-lo ≤ K)
    (steps : ∀ t, lo ≤ t → t < hi → (f (t+1):Int) ≤ Chart.positive b (-A) (hi-1-t) (f t))
    (top : K < p*b^n) (hp : p ≤ b) (j : Nat) :
    3*V b (n+1+j) (f hi) ≤ (6+4*p)*(b*(G b^n*T b^(1+j))) := by
  have base : 2 ≤ b := by omega
  have length : hi-lo ≤ p*b^n := by omega
  have inside : hi-lo ≤ b^(n+1+j) := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_add_right (n+1) j))
    rw [Nat.pow_succ']
    exact Nat.le_trans length (Nat.mul_le_mul_right _ hp)
  have budget := path hb cost span inside steps
  have paid := Nat.le_trans (sumLevels_mono _ length) (scale base hp n j)
  have upper := Nat.add_le_add (Nat.mul_le_mul_left 3 (start base init top hp j))
    (Nat.mul_le_mul_left (4*b) paid)
  apply Nat.le_trans (Nat.le_trans budget upper)
  rw [Nat.add_mul,show 6=3*2 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem passed (hb : 128 ≤ b) (depth : 1 ≤ n) (short : h ≤ b)
    (high : h*b^n*b ≤ x) :
    7*(W b h*(b*G b^n)) ≤ 8*V b (n+1) x := by
  have height := integral_mono (weight b) b 4 (n+1) b high
  rw [integral_full (by omega : 0 < b)] at height
  apply Nat.le_trans _ (Nat.mul_le_mul_left 8 height)
  have gain := Nat.mul_le_mul_left b (retained hb depth short)
  rw [Nat.mul_left_comm b 7,Nat.mul_left_comm b 8] at gain
  rw [Nat.mul_left_comm (W b h) b]
  exact gain

end Classification.General.WideReverse
