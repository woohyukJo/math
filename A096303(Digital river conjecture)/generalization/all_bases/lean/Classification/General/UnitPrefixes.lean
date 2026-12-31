import Classification.General.UnitAcross

/-! The high clock prefix pays for a leading one after the first
deadline and for a leading two after the delayed second crossing.
At the last aligned boundary before P it pays for two full digits
unless the two entry allowances already agree.
-/
namespace Classification.General.UnitTurn
open Matched UnitPrice

variable {b n j V lo hi T t q Y : Nat} {d : Int} {allow : Int → Prop} {x : Nat → Nat}

theorem next_block {S B : Nat} (a : B ∣ T) (h : B ∣ S) (room : S < T+B) : S ≤ T := by
  apply Nat.le_of_not_gt
  intro below
  have := Nat.le_of_dvd (by omega : 0 < S-T) (Nat.dvd_sub h a)
  omega

theorem in_digit (hb : 2 ≤ b) (hn : 1 ≤ n) (l : q*b^(n-1) < T) (u : T < b^n) :
    q+1 ≤ digits b T := by
  have eq := digits_top (h:=n) (q:=q) (t:=T-q*b^(n-1)) hb hn
    (by rwa [Nat.add_sub_of_le (Nat.le_of_lt l)])
  rw [Nat.add_sub_of_le (Nat.le_of_lt l)] at eq
  have nz : digits b (T-q*b^(n-1)) ≠ 0 :=
    fun h => (Nat.ne_of_gt (Nat.sub_pos_of_lt l)) ((TerminatingLimit.digits_zero_iff hb _).mp h)
  omega

theorem last_prefix (hb : 2 ≤ b) (room : j ≤ n) :
    digits b (b^n-b^j) + (b-1)*j = (b-1)*n := by
  have pos : 0 < b^j := Nat.pow_pos (by omega)
  have le := Nat.pow_le_pow_right (by omega : 0 < b) room
  have short := digits_complement hb j 0 pos
  rw [digits_zero,Nat.add_zero,Nat.sub_zero] at short
  have long := digits_complement hb n (b^j-1) (by omega)
  rwa [show b^n-1-(b^j-1) = b^n-b^j by omega,short] at long

theorem allowance (b n : Nat) : (b-1)*n ≤ cap b n :=
  Nat.mul_le_mul_left _ (Nat.le_max_right _ _)

theorem first_fresh (hb : 2 ≤ b) (cost : d ≤ 1) (seg : ExactPortion b d lo hi x)
    (l : lo ≤ t) (u : t < hi) (below : x t < b^n) :
    x (t+1) ≤ b^n+cap b n := by
  have := allowance b n
  have := digits_power_bound hb below
  have eq := seg t l u
  unfold Chart.positive at eq
  omega

theorem second_fresh (hb : 2 ≤ b) (cost : d ≤ 1) (seg : ExactPortion b d lo hi x)
    (l : lo ≤ t) (u : t < hi) (pos : 0 < t) (below : x t < 2*b^n) :
    x (t+1) ≤ 2*b^n+cap b n := by
  by_cases small : x t < b^n
  · have := first_fresh hb cost seg l u small
    omega
  have step := seg t l u
  have digit : digits b (x t) = 1+digits b (x t-b^n) := by
    have h := digits_prefix hb 1 n (x t-b^n) (by omega)
    rwa [Nat.one_mul,Nat.add_sub_of_le (by omega),digits_small hb _ hb] at h
  have clock : digits b t ≠ 0 :=
    fun h => (Nat.ne_of_gt pos) ((TerminatingLimit.digits_zero_iff hb _).mp h)
  have := allowance b n
  have := digits_power_bound hb (by omega : x t-b^n < b^n)
  unfold Chart.positive at step
  omega

variable (s : Scale b d allow n j V)
include s

theorem Scale.first_paid (beginning : b^(n-1)+b^(n-2) ≤ lo) (stop : hi ≤ b^n) :
    Paid b j (b^n) lo hi d := by
  have hb := s.base
  have hn := s.level
  intro T div l u
  have align : b^j ∣ b^(n-1)+b^(n-2) :=
    Nat.dvd_add (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega))
  have low := next_block div align (Nat.lt_of_le_of_lt beginning l)
  have pos : 0 < b^(n-2) := Nat.pow_pos (by omega)
  have := in_digit (q:=1) (by omega : 2 ≤ b) (by omega : 1 ≤ n) (by omega : 1*b^(n-1)<T)
    (by omega)
  rw [coefficient,WidePrice.digit_one (by omega)]
  omega

theorem Scale.second_paid (beginning : 2*b^n+b^j ≤ lo) (stop : hi ≤ b^(n+1)) :
    Paid b j (2*b^n) lo hi d := by
  have hb := s.base
  intro T div l u
  have := in_digit (q:=2) (by omega : 2 ≤ b) (by omega : 1 ≤ n+1)
    (by rw [Nat.add_sub_cancel]; omega : 2*b^(n+1-1)<T) (by omega)
  rw [coefficient,digits_shift (by omega),digits_small (by omega) 2 (by omega)]
  omega

theorem Scale.first_end (endpt : AtEnd b n j V (b^n) d (b^n) Y) :
    Y ≤ b^n+cap b n := by
  have hb := s.base
  have hn := s.level
  obtain ⟨weak,strong⟩ := endpt.2 (Nat.pow_dvd_pow _ (by omega))
  rcases s.strong with space|same
  · apply strong
    have := last_prefix (by omega : 2 ≤ b) (by omega : j ≤ n)
    have room := Nat.mul_le_mul_left (b-1) space
    rw [Nat.mul_add,Nat.mul_comm _ 3] at room
    rw [coefficient,WidePrice.digit_one (by omega)]
    omega
  rwa [same] at weak

end Classification.General.UnitTurn
