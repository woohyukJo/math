import ZeroCycle.Return
namespace ZeroCycle.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def H := (2*R.k₀+2)*D
def p₀ := R.k₀+3
def floor := 8*b

theorem Hbounds : 16*D ≤ R.H ∧ R.H ≤ D*D ∧ R.H+2*D+1 ≤ R.M := by
  have l := R.low
  have a : 16 ≤ 2*R.k₀+2 ∧ 2*R.k₀+2 ≤ D := by unfold k₀;omega
  have := Nat.mul_le_mul_right D a.1
  have := Nat.mul_le_mul_right D a.2
  unfold H
  rw [R.square]
  omega

theorem floorGrowth : R.floor+2*D*R.startup ≤ R.M := by
  have a := Nat.mul_le_mul_left D R.exponentBound
  have d := R.base
  have := R.low
  unfold floor
  rw [R.square]
  rw [Nat.mul_add,Nat.mul_left_comm D 2] at a
  rw [Nat.mul_assoc 2]
  omega

theorem starDigit {x : Nat} (l : x≤R.floor) : R.s x + 5 ≤ 2*D := by
  unfold floor at l
  have a : x/b<9 := (Nat.div_lt_iff_lt_mul R.pos).mpr (by have := R.pos;omega)
  have z := R.s_div x
  have := R.large
  have := R.low
  have := R.base
  have := Nat.mod_lt x R.pos
  rw [R.small (x/b) (by omega)] at z
  omega

theorem HDigit {x : Nat} (hx : x≤D*D) : R.s x + 2 ≤ 2*D := by
  have l := R.low
  have a := R.base
  have m := R.square
  let z := R.M-1-x
  have h : R.M>b ∧ b<z ∧ z<R.M := by unfold z;omega
  have c := R.complement 2 x (by change _<R.M;omega)
  change R.s z+R.s x=D*2 at c
  have t := R.s_div z
  have r : z/b < b := (Nat.div_lt_iff_lt_mul R.pos).mpr
    (by rw [← Nat.pow_two];exact h.2.2)
  have u : 1 ≤ z/b := (Nat.le_div_iff_mul_le R.pos).mpr (by rw [Nat.one_mul];omega)
  rw [R.small _ r] at t
  by_cases big : 2≤z/b
  · omega
  have p := Nat.div_add_mod z b
  rw [show z/b=1 by omega,Nat.mul_one] at p
  omega

theorem Hbound {x : Nat} (h : x≤R.H) : R.F x+4 ≤ R.H+2*D := by
  have a := R.Hbounds
  have g := R.HDigit (x:=x) (by omega)
  have l := R.low
  have r : 2*R.k₀+2 ≤ D := by unfold k₀;omega
  unfold F
  by_cases lo : x+2 ≤ R.H
  · omega
  by_cases eq : x=R.H
  · have z := R.smallMultiple _ 0 r R.dPos
    rw [Nat.mul_comm D,Nat.add_zero,← show R.H=(2*R.k₀+2)*D from rfl,← eq] at z
    split at z <;> omega
  have z := R.smallMultiple (2*R.k₀+1) (D-1) (by omega) (by omega)
  rw [if_pos (by omega),show D*(2*R.k₀+1)+(D-1)=x by
    have e : R.H=x+1 := by omega
    unfold H at e
    rw [show 2*R.k₀+2=2*R.k₀+1+1 by omega,Nat.succ_mul,Nat.mul_comm _ D] at e
    omega] at z
  omega

theorem floorTail (i : Nat) (l : b^4≤i+5*R.M) (h : i<b^4) :
    2*D≤R.s i+4 ∧ (b^4<i+5*R.M → 2*D≤R.s i+3) := by
  let u := b^4-1-i
  have hu : u<5*R.M := by unfold u; omega
  have d := R.complement 4 u (by unfold u;omega)
  rw [show b^4-1-u=i by unfold u;omega] at d
  let q := u/R.M
  let r := u%R.M
  have pm : 0<R.M := R.pow_pos 2
  have a : q<5 := (Nat.div_lt_iff_lt_mul pm).mpr hu
  have t : r<R.M := Nat.mod_lt _ pm
  have e : u=q*R.M+r := by unfold q r;rw [Nat.mul_comm,Nat.div_add_mod]
  have s1 := R.prefixSum q 2 r t
  change R.s (q*R.M+r)=_ at s1
  rw [← e,R.small q (by have := R.large;omega)] at s1
  have s2 := R.lowDigits 2 r t
  refine ⟨by omega,?_⟩
  intro strict
  by_cases big : q=4
  · rw [big] at e
    have v := R.complement 2 r t
    have w := R.s_pos (R.M-1-r) (by unfold u at *;omega)
    change R.s (R.M-1-r)+_=D*2 at v
    omega
  omega

end ZeroCycle.Radix
