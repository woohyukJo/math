import PowerFamily.Word
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def M := b^2
def B := b^3

theorem square : R.M = D*D + 2*D+1 := by
  unfold M
  rw [Nat.pow_two,R.base]
  arith

theorem squareLarge : 16*D+1 ≤ R.M := by
  have := Nat.mul_le_mul_left D R.low
  rw [R.square]
  omega

theorem cube : R.B=R.seedTime+R.M := by
  unfold seedTime M B
  rw [Nat.pow_succ,Nat.mul_comm _ b]
  have : b*b^2=D*b^2+b^2 := by
    conv => lhs;arg 1;rw [R.base]
    rw [Nat.succ_mul]
  exact this

theorem seedParamBounds :
    7*D-1 ≤ R.param R.k₀ ∧ R.param R.k₀ < R.M := by
  have a := R.k₀_bounds
  have := Nat.mul_le_mul_left D (by omega : 7≤R.k₀)
  have := Nat.mul_le_mul_left D (by omega : R.k₀≤D)
  rw [R.square]
  unfold param
  omega

theorem seedDigits (x : Nat) (h : x≤R.M+13*D) : R.s x≤2*D := by
  by_cases l : x<R.M
  · have := R.lowDigits 2 x l
    omega
  have m := R.squareLarge
  have w := R.prefixSum 1 2 (x-R.M) (by change _ < R.M;omega)
  rw [Nat.one_mul,R.small 1 R.nontriv] at w
  change R.s (R.M+(x-R.M))=_ at w
  rw [show R.M+(x-R.M)=x by omega] at w
  have c := R.complement 2 (x-R.M) (by change _<R.M;omega)
  have := R.s_pos (R.M-1-(x-R.M)) (by have := R.low;omega)
  unfold M at *
  omega

theorem seedNegative (x : Nat) (h : x+1≤3*D) : R.F x+2 ≤ 4*D := by
  have a := R.base
  have p := R.low
  unfold F
  by_cases large : 2*b≤x
  · have t := R.digit 2 (x-2*b) (by omega)
    rw [show b*2+(x-2*b)=x by omega,R.small 2 (by omega)] at t
    omega
  by_cases q : b≤x
  · have t := R.digit 1 (x-b) (by omega)
    rw [show b*1+(x-b)=x by omega,R.small 1 (by omega)] at t
    omega
  rw [R.small x (by omega)]
  omega

theorem seedCost (i : Nat) (l : R.seedTop ≤ i) (u : i<R.B) :
    D+1 ≤ R.s i ∧ R.s i ≤ 3*D ∧ (R.seedTop<i → D+2≤R.s i) := by
  have a := R.low
  have t := R.base
  have upper := R.lowDigits 3 i u
  rw [R.cube] at u
  unfold seedTop at *
  let x := i-R.seedTime
  have hx : b≤x ∧ x<R.M := by unfold x;omega
  have e := R.prefixSum D 2 x hx.2
  change R.s (R.seedTime+x)=_ at e
  rw [show R.seedTime+x=i by unfold x;omega,R.small D (by omega)] at e
  have p := R.s_pos x (by omega)
  refine ⟨by omega,by omega,?_⟩
  intro h
  have g : x/b<b := by
    apply (Nat.div_lt_iff_lt_mul R.pos).mpr
    rw [← Nat.pow_two];exact hx.2
  have d := Nat.div_add_mod x b
  have b1 : 1≤x/b := (Nat.le_div_iff_mul_le R.pos).mpr (by rw [Nat.one_mul];omega)
  have r := R.s_div x
  rw [R.small _ g] at r
  by_cases c : 2≤x/b
  · omega
  rw [show x/b=1 by omega,Nat.mul_one] at d
  unfold x at *
  omega

theorem seedHigh (i : Nat) (l : R.B-2*b+3 ≤ i) (u : i<R.B)
    (gap : i<R.B-b ∨ R.B-b+2≤i) : 2*D+2 ≤ R.s i := by
  have c := R.complement 3 i u
  have d := R.large
  have e := R.base
  change R.s (R.B-1-i)+R.s i=_ at c
  rcases gap with h|h
  · have t := R.digit 1 (R.B-1-i-b) (by omega)
    rw [Nat.mul_one,show b+(R.B-1-i-b)=R.B-1-i by omega,R.small 1 R.nontriv] at t
    omega
  rw [R.small _ (by omega)] at c
  omega

end PowerFamily.Radix
