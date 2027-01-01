import Classification.General.RadixCrossPower

/-! Dilate a fixed lower profile by any positive integer. One digit of the reference weight pays for a block of s digits of the new weight. -/
namespace Classification.General.Radix
namespace Crossing
open Mass

variable {z : Weight} {b d v n k x y s t j i p m W M U q R : Nat}

theorem block_power (pos : 0<s) (size : 80*s≤k) :
    79*k^s≤80*(k-1)^s := by
  have diff := power_difference (q:=k) (n:=k-1) (by omega) s
  have cap := Nat.mul_le_mul_right (k^s) size
  rw [Nat.mul_assoc,Nat.mul_comm k] at cap
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<k)
  rw [Nat.mul_assoc,Nat.mul_assoc];omega

theorem block_many (pos : 0<s) (size : 80*s≤k)
    (short : v≤s*t) (fit : v≤b) :
    79^t*k^b≤80^t*scaled (Inner.heavy k) b v := by
  have power := Nat.pow_le_pow_left (block_power pos size) t
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at power
  obtain ⟨e,eq⟩ := Nat.exists_eq_add_of_le short
  have small : 79^t*k^v≤80^t*(k-1)^v := by
    rw [eq,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc] at power
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans power
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le k 1) _)))
      (Nat.pow_pos (by omega))
  change _ ≤ 80^t*((k-1)^v*k^(b-v))
  have paid := Nat.mul_le_mul_right (k^(b-v)) small
  rwa [Nat.mul_assoc,Nat.mul_assoc (80^t),← Nat.pow_add,Nat.add_sub_of_le fit] at paid

def baseCheck (x y : Nat) : Prop :=
  let v := y-x+1
  100000*80^v*80^y < 100000*79^v*80^y+99999*79^y*80^v

instance (x y : Nat) : Decidable (baseCheck x y) := by unfold baseCheck;dsimp only;infer_instance

theorem expand (test : baseCheck x y) (pos : 0<s) (size : 80*s≤k)
    (fit : s*y+1≤b) :
    100000*k^b<100000*scaled (Inner.heavy k) b (s*y-s*x+1)+
      99999*scaled (Inner.heavy k) b (s*y-1) := by
  let v := y-x+1
  have small : s*y-s*x+1≤s*v := by unfold v;rw [Nat.mul_add,Nat.mul_sub,Nat.mul_one];omega
  have time := block_many pos size small (by omega : s*y-s*x+1≤b)
  have lift := block_many pos size (Nat.sub_le (s*y) 1) (by omega : s*y-1≤b)
  let a := scaled (Inner.heavy k) b (s*y-s*x+1)
  let c := scaled (Inner.heavy k) b (s*y-1)
  have main := Nat.mul_lt_mul_of_pos_right test (Nat.pow_pos (by omega : 0<k) (n:=b))
  change (100000*80^v*80^y)*k^b < (100000*79^v*80^y+99999*79^y*80^v)*k^b at main
  apply Nat.lt_of_mul_lt_mul_left (a:=80^v*80^y)
  calc
    _ = 100000*80^v*80^y*k^b := by ac_rfl
    _ < (100000*79^v*80^y+99999*79^y*80^v)*k^b := main
    _ = 100000*80^y*(79^v*k^b)+99999*80^v*(79^y*k^b) := by rw [Nat.add_mul];ac_rfl
    _ ≤ 100000*80^y*(80^v*a)+99999*80^v*(80^y*c) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ time) (Nat.mul_le_mul_left _ lift)
    _ = 80^v*80^y*(100000*a+99999*c) := by rw [Nat.mul_add];ac_rfl

theorem valid_at (test : baseCheck x y) (pos : 0<s) (size : 80*s≤k) (large : 12*k≤b)
    (width : m≤k) (pay : k*(k-1)^p≤k^p) (fit : s*y+1≤b) :
    TestKnot b m p (s*x) (s*y) := by
  have cal := calibrated (by omega : 41≤k) large width pay
  exact .inr ⟨_,cal,strict_of_powers cal.valid (by omega : s*y-1≤b)
    (by omega : s*y-s*x+1≤b) (decay (by omega : 2≤k) large) (expand test pos size fit) m⟩
end Crossing

end Classification.General.Radix
