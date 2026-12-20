import Init
namespace PowerFamily

/-- Normalize distributive products before Presburger arithmetic. -/
macro "arith" : tactic => `(tactic| (
  (try simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
    Nat.one_mul, Nat.zero_mul, Nat.mul_one, Nat.mul_zero, Nat.reduceMul,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm, Int.one_mul, Int.zero_mul, Int.mul_one, Int.mul_zero,
    Int.natCast_add, Int.natCast_mul] at *)
  (try simp only [← Nat.mul_assoc, ← Int.mul_assoc] at *)
  omega))

structure Radix where
  a : Nat
  b : Nat
  D : Nat
  ha : 4 ≤ a
  power : D=2^a
  base : b=D+1

namespace Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem low : 16 ≤ D := by rw [R.power]; exact Nat.pow_le_pow_right (by decide : 0<2) R.ha
theorem large : 17 ≤ b := by rw [R.base];have := R.low;omega
theorem pos : 0 < b := Nat.lt_of_lt_of_le (by decide : 0<17) R.large
theorem nontriv : 1 < b := Nat.lt_of_lt_of_le (by decide : 1<17) R.large
theorem dPos : 0 < D := Nat.lt_of_lt_of_le (by decide : 0<16) R.low


theorem exponentBound : 2*R.a+8 ≤ D := by
  suffices ∀ n, 4 ≤ n → 2*n+8 ≤ 2^n by rw [R.power];exact this R.a R.ha
  intro n hn
  induction hn with
  | refl => decide
  | step _ ih => rw [Nat.pow_succ];omega

theorem pow_pos (k : Nat) : 0 < b^k := Nat.pow_pos R.pos
theorem pow_mono {i j : Nat} (h : i ≤ j) : b^i ≤ b^j := Nat.pow_le_pow_right R.pos h
theorem grows (n : Nat) : n < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.mul_le_mul_left (b^n) R.large
    rw [Nat.pow_succ]
    omega

def s (x : Nat) : Nat :=
  if x=0 then 0 else x%b + s (x/b)
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) R.nontriv

def F (x : Nat) := x+R.s x
def T (d x : Nat) := R.F x+d

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => iter f n (f x)

def Meet (e x y : Nat) := ∃ i j, iter (R.T e) i x = iter (R.T e) j y
def Claim := ∀ e x y, (0<e ∨ 0<x) → (0<e ∨ 0<y) → R.Meet e x y

theorem s_zero : R.s 0=0 := by rw [s]; simp
theorem s_div (x : Nat) : R.s x=R.s (x/b)+x%b := by
  by_cases h : x=0
  · subst x; simp [R.s_zero]
  rw [s, if_neg h, Nat.add_comm]

theorem digit (p i : Nat) (hi : i<b) : R.s (b*p+i) = R.s p + i := by
  rw [R.s_div (b*p+i),Nat.mul_add_div R.pos,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,
      Nat.div_eq_of_lt hi,Nat.add_zero]

theorem small (x : Nat) (h : x<b) : R.s x=x := by
  simpa [R.s_zero] using R.digit 0 x h

theorem s_pos (x : Nat) (hx : 0<x) : 0<R.s x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x < b
    · rwa [R.small x h]
    have t := ih (x/b) (Nat.div_lt_self hx R.nontriv)
      ((Nat.le_div_iff_mul_le R.pos).mpr (by rw [Nat.one_mul];omega))
    rw [R.s_div x];omega

theorem s_self (x : Nat) : R.s x ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · subst x;rw [R.s_zero];omega
    have t := ih (x/b) (Nat.div_lt_self (by omega) R.nontriv)
    have := Nat.div_add_mod x b
    have := Nat.le_mul_of_pos_left (x/b) R.pos
    rw [R.s_div x];omega

theorem lowDigits (m x : Nat) (hx : x < b^m) : R.s x ≤ D*m := by
  induction m generalizing x with
  | zero => rw [Nat.pow_zero] at hx;rw [show x=0 by omega,R.s_zero];omega
  | succ m ih =>
    rw [Nat.pow_succ] at hx
    have := ih (x/b) ((Nat.div_lt_iff_lt_mul R.pos).mpr hx)
    have := Nat.mod_lt x R.pos
    have := R.base
    rw [R.s_div x,Nat.mul_succ];omega

theorem prefixSum (q m x : Nat) (hx : x < b^m) :
    R.s (q*b^m+x) = R.s q+R.s x := by
  induction m generalizing x with
  | zero =>
    rw [Nat.pow_zero] at hx
    simp [show x=0 by omega,R.s_zero]
  | succ m ih =>
    rw [Nat.pow_succ] at hx
    have e : q*b^(m+1)+x=b*(q*b^m+x/b)+x%b := by
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_add, Nat.mul_comm b (q*b^m),Nat.add_assoc,Nat.div_add_mod]
    rw [e,R.digit _ _ (Nat.mod_lt _ R.pos),ih (x/b) ((Nat.div_lt_iff_lt_mul R.pos).mpr hx),
      R.s_div x,Nat.add_assoc]

theorem powSum (p : Nat) : R.s (b^p) = 1 := by
  simpa [R.small 1 R.nontriv,R.s_zero] using R.prefixSum 1 p 0 (R.pow_pos _)

theorem complement (m x : Nat) (hx : x < b^m) :
    R.s (b^m-1-x)+R.s x = D*m := by
  induction m generalizing x with
  | zero =>
    rw [Nat.pow_zero] at hx
    simp [show x=0 by omega,R.s_zero]
  | succ m ih =>
    rw [Nat.pow_succ] at hx ⊢
    have hdiv := (Nat.div_lt_iff_lt_mul R.pos).mpr hx
    have hmod := Nat.mod_lt x R.pos
    have ha := R.base
    have hd := Nat.div_add_mod x b
    have l := Nat.mul_le_mul_left b hdiv
    rw [Nat.mul_succ] at l
    have e : b^m*b-1-x=b*(b^m-1-x/b)+(D-x%b) := by
      rw [Nat.mul_comm (b^m) b,Nat.mul_sub,Nat.mul_sub,Nat.mul_one]
      omega
    rw [e,R.digit _ _ (by omega),R.s_div x,Nat.mul_succ]
    have := ih _ hdiv
    omega

end Radix
end PowerFamily
