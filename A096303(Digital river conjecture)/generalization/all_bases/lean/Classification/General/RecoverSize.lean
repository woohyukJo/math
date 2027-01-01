import Classification.General.RecoverLaw
import Classification.General.Columns
import Classification.General.LeftBlock

/-!
A neighborhood of a carry of exact order k wide enough for both
the signed and centered comparisons. All intervening states are
shown positive before using the signed recovery test.
-/
namespace Classification.General.Recover

variable {b k W t E R j n : Nat}

def radius (b k : Nat) := 3*b*k

def window (b k E R : Nat) := (b*k+E+R+1)*radius b k

theorem space (hb : 11 ≤ b) (hE : E ≤ b^3) (hR : R ≤ 2*b) (hk : 6 ≤ k) :
    window b k E R < b^k := by
  have base : window b 6 E R < b^6 := by
    have big := Nat.mul_le_mul hb hb
    rw [← Nat.pow_two,← Nat.pow_two] at big
    have room := Nat.mul_le_mul_right b big
    rw [← Nat.pow_succ,show (Nat.succ 2)=3 by decide] at room
    have pos : 0 < b^4 := Nat.pow_pos (by omega)
    calc
      _ ≤ (2*b^3)*(18*b) := Nat.mul_le_mul (by omega)
        (by unfold radius; rw [Nat.mul_right_comm]; omega)
      _ = 36*b^4 := by
        rw [show b^4 = b^3*b from Nat.pow_succ _ _]
        rw [show (36:Nat) = 2*18 by decide]
        ac_rfl
      _ < b^2*b^4 := Nat.mul_lt_mul_of_pos_right (by omega) pos
      _ = _ := (Nat.pow_add b 2 4).symm
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : k+1 = 6
    · rw [eq]; exact base
    have large : 6 ≤ k := by omega
    have low := Nat.le_mul_of_pos_right b (by omega : 0 < k)
    have step : b*(k+1)+E+R+1 ≤ 2*(b*k+E+R+1) := by rw [Nat.mul_succ]; omega
    have step' : radius b (k+1) ≤ 2*radius b k := by
      rw [radius,radius,Nat.mul_left_comm 2 (3*b)]
      exact Nat.mul_le_mul_left _ (by omega : k+1 ≤ 2*k)
    calc
      _ ≤ 2*(b*k+E+R+1)*(2*radius b k) := Nat.mul_le_mul step step'
      _ = 4*window b k E R := by unfold window; rw [show (4:Nat)=2*2 by decide]; ac_rfl
      _ < 4*b^k := Nat.mul_lt_mul_of_pos_left (ih large) (by decide)
      _ ≤ b*b^k := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (Nat.pow_succ' (n:=k)).symm

structure Pivot (b k W : Nat) : Prop where
  base : 11 ≤ b
  high : 6 ≤ k
  dvd : b^k ∣ W
  exact : ¬ b^(k+1) ∣ W

namespace Pivot

variable (p : Pivot b k W)
include p

theorem positive : 0 < W := by
  have : W ≠ 0 := by intro h; apply p.exact; rw [h]; exact Nat.dvd_zero _
  omega

theorem wide : b^k ≤ W := Nat.le_of_dvd p.positive p.dvd

theorem hb : 2 ≤ b := Nat.le_trans (by decide) p.base

theorem before (low : t < W) (fit : W ≤ t+b^k) :
    digits b t + digits b (W-1-t) + 1 = digits b W + (b-1)*k := by
  obtain ⟨q,eq⟩ := p.dvd
  rw [Nat.mul_comm] at eq
  have pos : 0 < q := by
    have := p.positive
    by_cases h : q=0
    · rw [h,Nat.zero_mul] at eq; omega
    omega
  have aim := digits_before_boundary p.hb pos k (W-1-t) (by omega)
  have last := digits_before_boundary p.hb pos k 0 (Nat.pow_pos (by have := p.hb; omega))
  rw [← eq,show W-1-(W-1-t) = t by omega] at aim
  rw [← eq,Nat.sub_zero,digits_zero,Nat.add_zero] at last
  have top := digits_pred p.hb p.dvd p.exact
  omega

theorem after (low : W ≤ t) (fit : t < W+b^k) :
    digits b t = digits b W + digits b (t-W) := by
  obtain ⟨q,eq⟩ := p.dvd
  rw [Nat.mul_comm] at eq
  have h := digits_prefix p.hb q k (t-W) (by omega)
  rw [← eq,Nat.add_sub_of_le low] at h
  rw [h,show digits b W = digits b q by rw [eq,digits_shift p.hb]]

theorem span (lo : W ≤ t+b^k) (hi : t < W+b^k) :
    digits b W ≤ digits b t + 1 ∧ digits b t ≤ digits b W + (b-1)*k := by
  by_cases lt : t < W
  · have := p.before lt lo
    have := digits_power_bound p.hb (by omega : W-1-t < b^k)
    omega
  rw [p.after (by omega) hi]
  have := digits_power_bound p.hb (by omega : t-W < b^k)
  omega

end Pivot
end Classification.General.Recover
