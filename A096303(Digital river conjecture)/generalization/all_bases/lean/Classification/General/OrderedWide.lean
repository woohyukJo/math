import Classification.General.OrderedWeight
import Classification.General.OrderedGrowth

/-! The large-jump branch of OrderedCharge (6). Its two finite rational
tests are the initial bound and the ratio bound. All larger lengths follow
by induction. -/

namespace Classification.General.OrderedCharge
open Mass

def geometric (N D A : Nat) : Nat → Nat
  | 0 => A+1
  | s+1 => geometric N D A s * D + N^(s+1)

/-- N/D = r^(-b). The check is uniform over every jump beyond T. -/
structure Wide (z : Weight) (b A gap : Nat) : Prop where
  ratio : (A+1)*z.n^b + z.q^b ≤ (A+1)*z.q^b
  first : ((A+1)*z.n^b + z.q^b)*z.n^gap ≤ z.n^b*z.q^gap

variable {z : Weight} {N D A b gap n q S u v : Nat}

private theorem power_price {K m e : Nat} (hb : 0 < b) (depth : b*m ≤ e*2)
    (price : K^2*60^m ≤ 163^2*163^m) : K*(b-1)^e ≤ 163*b^e := by
  have h := Nat.pow_le_pow_left (exponential_lower hb) m
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
  have square : K^2 * (b-1)^(b*m) ≤ 163^2*b^(b*m) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 60) (n := m))
    calc
      _ = K^2*60^m*(b-1)^(b*m) := by ac_rfl
      _ ≤ 163^2*163^m*(b-1)^(b*m) := Nat.mul_le_mul_right _ price
      _ ≤ 163^2*(60^m*b^(b*m)) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h
      _ = _ := by ac_rfl
  obtain ⟨a, eq⟩ := Nat.exists_eq_add_of_le depth
  have padded := Nat.mul_le_mul square (Nat.pow_le_pow_left (Nat.sub_le b 1) a)
  rw [Nat.mul_assoc, Nat.mul_assoc (163^2), ← Nat.pow_add, ← Nat.pow_add, ← eq,
    Nat.pow_mul, Nat.pow_mul b, ← Nat.mul_pow, ← Nat.mul_pow] at padded
  exact Nat.le_of_not_gt fun wrong =>
    Nat.not_le_of_gt (Nat.pow_lt_pow_left wrong (by decide : 2 ≠ 0)) padded

private theorem automatic {K m : Nat} (hb : 0 < b) (pos : 0 < A)
    (room : b ≤ gap) (depth : b*m ≤ (gap-b)*2) (size : (A+1)*60+163 ≤ K)
    (price : K^2*60^m ≤ 163^2*163^m) : Wide (weight b) b A gap := by
  have exp := exponential_lower hb
  have cap : 163*((A+1)*(b-1)^b + b^b) ≤ K*b^b := by
    calc
      _ = (A+1)*(163*(b-1)^b)+163*b^b := by rw [Nat.mul_add, Nat.mul_left_comm]
      _ ≤ (A+1)*(60*b^b)+163*b^b := Nat.add_le_add_right (Nat.mul_le_mul_left _ exp) _
      _ = ((A+1)*60+163)*b^b := by rw [Nat.add_mul ((A+1)*60), Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ size
  constructor
  · change (A+1)*(b-1)^b + b^b ≤ (A+1)*b^b
    have h := Nat.mul_le_mul_left (A+1) (by omega : 2*(b-1)^b ≤ b^b)
    have ht := Nat.mul_le_mul_right (b^b) (by omega : 2 ≤ A+1)
    rw [Nat.mul_left_comm] at h
    omega
  · change ((A+1)*(b-1)^b + b^b)*(b-1)^gap ≤ (b-1)^b*b^gap
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 163)
    calc
      _ = 163*((A+1)*(b-1)^b + b^b)*(b-1)^gap := by ac_rfl
      _ ≤ K*b^b*(b-1)^gap := Nat.mul_le_mul_right _ cap
      _ = (K*(b-1)^(gap-b))*(b^b*(b-1)^b) := by
        rw [← Nat.pow_sub_mul_pow (b-1) room]; ac_rfl
      _ ≤ (163*b^(gap-b))*(b^b*(b-1)^b) :=
        Nat.mul_le_mul_right _ (power_price hb depth price)
      _ = _ := by rw [← Nat.pow_sub_mul_pow b room]; ac_rfl

/-- The two numerical inequalities for all allowed offsets. The only
    fixed checks left are comparisons of powers of small integers. -/
theorem wide_of_size {M T p : Nat} (hb : 11 ≤ b) (hm : 1 ≤ M ∧ M ≤ 9)
    (ht : T = if M ≤ 5 then 4 else 5) (hp : p ≤ b/2) :
    Wide (weight b) b (M+T-1) (b*(T+1) - (p+2*(b-1))) := by
  split at ht
  · subst T
    apply automatic (K := 703) (m := 3) <;> first | omega | decide
  · subst T
    apply automatic (K := 1003) (m := 4) <;> first | omega | decide

theorem geometric_step (ratio : (A+1)*D+N ≤ (A+1)*N) (s : Nat) :
    geometric N D A (s+1) ≤ geometric N D A s*N := by
  induction s with
  | zero => simpa [geometric] using ratio
  | succ s ih =>
    calc
      _ = geometric N D A (s+1)*D + N^(s+2) := rfl
      _ ≤ geometric N D A s*N*D + N^(s+2) := Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = _ := by rw [geometric, Nat.add_mul, Nat.pow_succ N (s+1),
          Nat.mul_right_comm (geometric _ _ _ s)]

theorem Wide.series (test : Wide z b A gap) (s : Nat) :
    geometric (z.q^b) (z.n^b) A (s+1) * z.n^gap ≤ z.n^b*z.q^(gap+b*s) := by
  induction s with
  | zero => simpa [geometric] using test.first
  | succ s ih =>
    calc
      _ ≤ geometric (z.q^b) (z.n^b) A (s+1)*z.q^b*z.n^gap :=
        Nat.mul_le_mul_right _ (geometric_step test.ratio _)
      _ = geometric (z.q^b) (z.n^b) A (s+1)*z.n^gap*z.q^b := Nat.mul_right_comm _ _ _
      _ ≤ z.n^b*z.q^(gap+b*s)*z.q^b := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_succ, Nat.add_assoc]

def segment (z : Weight) (b A n q count : Nat) :=
  sumLevels (fun i => rowWeight z b A n (q+i)) count

theorem segment_price (hb : 2 ≤ b) (hz : z.Valid) (hq : q < b^n) (A s : Nat) :
    segment z b A n q (A+1+s) * (z.n^b)^s ≤
      levelMass z b n q * geometric (z.q^b) (z.n^b) A s := by
  induction s with
  | zero =>
    rw [segment, Nat.add_zero, Nat.pow_zero, Nat.mul_one, geometric,
      Nat.mul_comm (levelMass _ _ _ _), ← sumLevels_const]
    exact sumLevels_le fun i hi => row_le hb hz (Nat.le_of_lt_succ hi)
  | succ s ih =>
    have last := row_price hb hz hq A (A+1+s)
    rw [show A+1+s-A = s+1 by omega] at last
    have old := Nat.mul_le_mul_right (z.n^b) ih
    rw [Nat.mul_assoc (segment _ _ _ _ _ _), ← Nat.pow_succ, Nat.mul_assoc
      (levelMass _ _ _ _)] at old
    rw [segment, ← Nat.add_assoc (A+1), sumLevels, Nat.add_mul, geometric, Nat.mul_add]
    exact Nat.add_le_add old last

theorem Wide.segment_bound (test : Wide z b A gap) (hb : 2 ≤ b)
    (hz : z.Valid) (hq : q < b^n) (s : Nat) :
    segment z b A n q (A+1+(s+1)) * z.n^(gap+b*s) ≤
      levelMass z b n q * z.q^(gap+b*s) := by
  let V := segment z b A n q (A+1+(s+1))
  have upper := segment_price hb hz hq A (s+1)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hz.1 (n := b))
  calc
    _ = V*(z.n^b)^(s+1)*z.n^gap := by
      unfold V
      rw [Nat.pow_succ (z.n^b), Nat.pow_add, Nat.pow_mul z.n]
      ac_rfl
    _ ≤ levelMass z b n q * geometric (z.q^b) (z.n^b) A (s+1) * z.n^gap :=
      Nat.mul_le_mul_right _ upper
    _ ≤ levelMass z b n q * (z.n^b*z.q^(gap+b*s)) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (test.series s)
    _ = _ := by ac_rfl

theorem Wide.integral_bound (test : Wide z b A gap) (hb : 2 ≤ b)
    (hz : z.Valid) (hq : q < b^n) (hS : 0 < S) (s : Nat)
    (lo : q*S ≤ u) (hi : v ≤ (q+(A+1+(s+1)))*S) :
    (integral z b A n S v - integral z b A n S u) * z.n^(gap+b*s) ≤
      S * levelMass z b n q * z.q^(gap+b*s) := by
  have low := integral_mono z b A n S lo
  have high := integral_mono z b A n S hi
  rw [integral_full hS] at low
  rw [integral_full hS, sumLevels_split, Nat.mul_add] at high
  have diff : integral z b A n S v - integral z b A n S u ≤
      S * segment z b A n q (A+1+(s+1)) := by
    unfold segment
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ diff)
  rw [Nat.mul_assoc, Nat.mul_assoc S]
  exact Nat.mul_le_mul_left _ (test.segment_bound hb hz hq s)

end Classification.General.OrderedCharge
