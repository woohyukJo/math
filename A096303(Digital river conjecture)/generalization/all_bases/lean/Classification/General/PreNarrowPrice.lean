import Classification.General.PreNarrowGap
import Classification.General.WideMove

/-!
All signed slope exponents are compared at the same rational weight.
Negative exponents use F ≥ 1, exponent zero uses the unit floor and
exponent one only needs the floor a+m. For larger exponents, F*z < 1
and the quadratic lower bound leave more than enough room.
-/
namespace Classification.General.PreNarrow
open Mass Matched LinePortion LinePrice
open OrderedCharge (Compare)

variable {b m n L : Nat} {z : Weight} {a d c v : Int} {allow : Int → Prop}

structure Price (b m : Nat) (z : Weight) : Prop where
  weight : z.Valid
  low : D b m z ≤ F b m z
  high : F b m z*z.n ≤ D b m z*z.q
  gap : F b m z*z.n*before z b (b-1) < D b m z*z.q*before z b m

theorem exists_price (hb : 2 ≤ b) (hm : 1 ≤ m) (width : m < b) :
    ∃ z, Price b m z := by
  obtain ⟨z,hz,low,small⟩ := rational_root hb hm
  have gap := mass_gap hz hb hm width low small
  have monotone := before_mono hz (by omega : m ≤ b-1) (by omega : b-1 ≤ b)
  have high := Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_lt_of_le gap (Nat.mul_le_mul_left _ monotone))
  exact ⟨z,hz,low,Nat.le_of_lt high,gap⟩

private theorem down (hb : 2 ≤ b) (price : Price b m z) (n : Nat) :
    Compare z ((z.q^(b-1))^(n+1)*D b m z)
      ((geom z b)^(n+1)*F b m z) 0 m := by
  have larger := head_le price.weight (by omega : 1 ≤ b)
  unfold Compare
  rw [Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one,
    Nat.pow_succ (z.q^(b-1)),Nat.pow_succ (geom z b)]
  calc
    _ = (z.q^(b-1))^n*D b m z*D b m z := by unfold D; ac_rfl
    _ ≤ (geom z b)^n*F b m z*F b m z :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left larger _) price.low) price.low
    _ = _ := by unfold F; ac_rfl

private theorem up (price : Price b m z) (n : Nat) :
    Compare z ((geom z b)^(n+1)*D b m z)
      ((z.q^(b-1))^(n+1)*F b m z) (m+(m+1)*n) 0 := by
  unfold Compare
  rw [Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one,
    Nat.pow_succ (z.q^(b-1)),Nat.pow_succ (geom z b),
    Nat.pow_add z.n, Nat.pow_add z.q m, Nat.pow_mul z.n,Nat.pow_mul z.q (m+1)]
  calc
    _ = (F b m z*z.n)^n*(F b m z*D b m z) := by
      unfold F; rw [Nat.pow_succ z.n m]; simp only [Nat.mul_pow]; ac_rfl
    _ ≤ (D b m z*z.q)^n*(F b m z*D b m z) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left price.high _)
    _ = _ := by
      unfold D; rw [Nat.pow_succ z.q m]; simp only [Nat.mul_pow]; ac_rfl

theorem enough (hb : 11 ≤ b) (width : m < b) (n : Nat) :
    (b+2)/3+m+(m+1)*(n+1) ≤ b^(n+2)/2 := by
  have size (j : Nat) : 2*(j+3) ≤ b^(j+1) := by
    induction j with
    | zero => rw [Nat.zero_add,Nat.pow_one];omega
    | succ j ih =>
      have := Nat.mul_le_mul_left (b^(j+1)) (by omega : 2 ≤ b)
      rw [Nat.pow_succ b (j+1)]
      omega
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  have span : (b+2)/3+m+(m+1)*(n+1) ≤ b*(n+3) := by
    have := Nat.mul_le_mul_right (n+1) (show m+1 ≤ b from width)
    rw [show n+3=(n+1)+2 by omega,Nat.mul_add b (n+1) 2]
    omega
  calc
    _ ≤ b*(n+3)*2 := Nat.mul_le_mul_right _ span
    _ = b*(2*(n+3)) := by ac_rfl
    _ ≤ b*b^(n+1) := Nat.mul_le_mul_left _ (size n)
    _ = _ := (Nat.pow_succ' (n:=n+1)).symm

def level (b : Nat) (z : Weight) (v : Int) := Rate.pow ⟨geom z b,z.q^(b-1)⟩ v

theorem comparison (hb : 11 ≤ b) (small : m < b) (width : a-d = ↑m)
    (cap : a ≤ ↑((b+2)/3 : Nat)) (price : Price b m z)
    (peak : LinearPeak b d L allow)
    (unit : ∀ c, Realizes b c 0 allow → a ≤ c)
    (speed : ∀ c, Realizes b c 1 allow → a+m ≤ c)
    (line : Realizes b c v allow) :
    Compare z ((level b z v).num*D b m z) ((level b z v).den*F b m z)
      (c-a).toNat (-(c-a)).toNat := by
  have slow := line.coefficient_lower (by omega) peak
  simp only [level,Rate.pow]
  cases v with
  | negSucc n =>
    simp only [Int.toNat_negSucc,Int.neg_negSucc,Int.toNat_ofNat,Nat.pow_zero,Nat.one_mul]
    exact OrderedCharge.Compare.move price.weight (down (by omega : 2 ≤ b) price n) (by omega)
  | ofNat j =>
    have neg : (-(Int.ofNat j)).toNat = 0 := by rw [Int.ofNat_eq_coe]; omega
    rw [neg]
    simp only [Int.ofNat_eq_coe,Int.toNat_ofNat,Nat.pow_zero,Nat.mul_one]
    cases j with
    | zero =>
      have := unit _ line
      rw [Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
      apply OrderedCharge.Compare.move (i:=0) (j:=0) price.weight _ (by omega)
      simpa only [Compare,Nat.pow_zero,Nat.mul_one] using price.low
    | succ n =>
      apply OrderedCharge.Compare.move price.weight (up price n)
      cases n with
      | zero =>
        have := speed _ line
        rw [Nat.mul_zero]
        omega
      | succ n =>
        have fast := line.high_line hb (by omega)
        have bound := enough hb small n
        change (↑(b^(n+2)/2 : Nat) : Int) < c at fast
        omega

end Classification.General.PreNarrow
