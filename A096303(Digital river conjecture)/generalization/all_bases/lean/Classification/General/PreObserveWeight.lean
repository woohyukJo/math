import Classification.General.PreNarrowGap
import Classification.General.OrderedGrowth

/-!
A weak rational weight for the two observations in VariableHeights §4.
With z=1-1/(12b) every digit costs at least 11/12 of a full unit.
At the same time L*z^M ≤ 1 with 2(M+b) ≤ b². This accommodates
the existing lower bound b^v/2 for high lines.
-/
namespace Classification.General.PreObserve
open Mass

def z (b : Nat) : Weight := ⟨12*b-1,12*b⟩
def T (b : Nat) := (z b).q^(b-1)
def G (b : Nat) := geom (z b) b
def M (b : Nat) := (12*b)*((b-4)/24)

variable {b i j : Nat}

theorem valid (hb : 128 ≤ b) : (z b).Valid := by
  change 0 < 12*b-1 ∧ 12*b-1 < 12*b
  omega

theorem one_digit (hb : 128 ≤ b) (hi : i ≤ b) :
    11*(z b).q^i ≤ 12*(z b).n^i := by
  have h := power_difference (q:=12*b) (n:=12*b-1) (by omega) i
  have le := Nat.mul_le_mul_right ((12*b)^i) hi
  rw [Nat.mul_comm _ (12*b),Nat.mul_comm ((12*b-1)^i)] at h
  change 11*(12*b)^i ≤ 12*(12*b-1)^i
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b)
  rw [← Nat.mul_assoc,← Nat.mul_assoc b 12,Nat.mul_comm b 12]
  have aux : 12*b*(12*b)^i = b*11*(12*b)^i+b*(12*b)^i := by
    rw [← Nat.add_mul,show b*11+b=12*b by omega]
  omega

theorem digit_cost (hb : 128 ≤ b) (hi : i < b) :
    11*T b ≤ 12*digit (z b) b i := by
  have h := Nat.mul_le_mul_right ((z b).q^(b-1-i))
    (one_digit hb (Nat.le_of_lt hi))
  rw [Nat.mul_assoc,Nat.mul_assoc 12,← Nat.pow_add,Nat.add_sub_of_le (by omega : i ≤ b-1)] at h
  exact h

theorem tail_cost (hb : 128 ≤ b) (hj : j ≤ b) :
    11*((b-j)*T b) ≤ 12*(G b-before (z b) b j) := by
  have hz := valid hb
  have all : before (z b) b j + sumLevels (fun i => digit (z b) b (j+i)) (b-j) = G b := by
    rw [← sumLevels_digit hz hj,← sumLevels_split,Nat.add_sub_of_le hj,
      sumLevels_digit hz (Nat.le_refl b),before_all]
    rfl
  change _ ≤ 12*(G b-_)
  rw [← all,Nat.add_sub_cancel_left,← sumLevels_const (T b) (b-j),← sumLevels_mul,← sumLevels_mul]
  apply sumLevels_le
  intro i hi
  exact digit_cost hb (by omega)

theorem slow (hb : 128 ≤ b) : T b*(z b).q^b ≤ G b*(z b).n^b := by
  have total := tail_cost hb (Nat.zero_le b)
  rw [before_zero,Nat.sub_zero,Nat.sub_zero] at total
  have size := Nat.mul_le_mul_right (T b) hb
  have large : 2*T b ≤ G b := by omega
  have cost := one_digit hb (Nat.le_refl b)
  calc
    _ ≤ T b*(2*(z b).n^b) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*T b*(z b).n^b := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ large

private theorem powers (j : Nat) : (24*(j+5)+27)*60^(j+5) ≤ 163^(j+5) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have size : (24*(j+1+5)+27)*60 ≤ (24*(j+5)+27)*163 := by omega
    rw [Nat.pow_succ 60 (j+5), Nat.pow_succ 163 (j+5)]
    calc
      _ = (24*(j+1+5)+27)*60*60^(j+5) := by ac_rfl
      _ ≤ (24*(j+5)+27)*163*60^(j+5) := Nat.mul_le_mul_right _ size
      _ = (24*(j+5)+27)*60^(j+5)*163 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem fast (hb : 128 ≤ b) : G b*(z b).n^M b ≤ T b*(z b).q^M b := by
  let k := (b-4)/24
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le (by unfold k; omega : 5 ≤ k)
  have factor : b*60^k ≤ 163^k := by
    have wide : b ≤ 24*k+27 := by unfold k; omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ wide) (by
      rw [eq,Nat.add_comm 5 j]
      exact powers j)
  have rate := Nat.pow_le_pow_left
    (OrderedCharge.exponential_lower (by omega : 0 < 12*b)) k
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at rate
  have discount : b*(z b).n^M b ≤ (z b).q^M b := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 60) (n:=k))
    rw [← Nat.mul_assoc,Nat.mul_comm _ b]
    exact Nat.le_trans (Nat.mul_le_mul_right _ factor) rate
  have top : G b ≤ b*T b := PreNarrow.cap (valid hb) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_right _ top)
    (by rw [Nat.mul_comm b (T b),Nat.mul_assoc]; exact Nat.mul_le_mul_left _ discount)

theorem exponent (hb : 128 ≤ b) (n : Nat) : b+M b*(n+1) ≤ b^(n+2)/2 := by
  have base : 2*b+2*M b ≤ b^2 := by
    have h := Nat.mul_le_mul_right b (by omega : 2+24*((b-4)/24) ≤ b)
    rw [Nat.add_mul,Nat.mul_right_comm 24 _ b] at h
    unfold M
    rw [← Nat.mul_assoc 2 (12*b),← Nat.mul_assoc 2 12,Nat.pow_two]
    exact h
  have room := pow_grows (by omega : 2 ≤ b) n
  have low : n+1 ≤ b^n := room
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  calc
    _ ≤ (2*b+2*M b)*(n+1) := by
      have := Nat.le_mul_of_pos_right (2*b) (by omega : 0 < n+1)
      rw [Nat.add_mul,Nat.add_mul (2*b),Nat.mul_assoc 2 (M b)]
      rw [Nat.mul_comm b 2,Nat.mul_comm _ 2]
      omega
    _ ≤ b^2*b^n := Nat.mul_le_mul base low
    _ = _ := by rw [Nat.pow_add,Nat.mul_comm]

end Classification.General.PreObserve
