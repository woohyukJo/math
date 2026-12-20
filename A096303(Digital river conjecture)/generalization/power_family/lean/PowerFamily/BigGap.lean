import PowerFamily.Transfer
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem div32 (h : 5≤R.a) : D=32*(D/32) := by
  have e : D=32*2^(R.a-5) := by
    rw [R.power,show 32=2^5 by rfl,← Nat.pow_add,Nat.add_sub_of_le h]
  rw [e,Nat.mul_div_cancel_left _ (by decide : 0<32)]

theorem spanBound {u m w n j : Nat} (e : D=32*u) (hu : 1≤u)
    (step : w=m+j*u) (r : Nat) (hn : r*u≤n) (h : 2*j*33^3 ≤ 32*32*(r*r)) :
    2*(w*R.B) ≤ 2*(m*R.B)+D*D*(n*n) := by
  have ub : b ≤ 33*u := by rw [R.base];omega
  have t := Nat.mul_le_mul_left (2*j*u) (Nat.pow_le_pow_left ub 3)
  have q := Nat.mul_le_mul_right (u*u*u*u) h
  have d := Nat.mul_le_mul_left (D*D) (Nat.mul_le_mul hn hn)
  rw [e] at d ⊢
  rw [step,Nat.add_mul,Nat.mul_add]
  apply Nat.add_le_add_left
  unfold B
  refine Nat.le_trans ?_ d
  rw [show (33*u)^3=(33*u)*(33*u)*(33*u) by rw [Nat.pow_succ,Nat.pow_two]] at t
  rw [show 33^3=35937 by decide] at q
  clear d
  arith

theorem finalLevel {u : Nat} (e : D=32*u) (hu : 1≤u) : R.Δ ≤ R.levelAt (14*u) := by
  have k : R.p₀=8*u+6 := by unfold p₀ k₀;omega
  have g : R.B=b*(b*b) := by rw [R.Bmul,M,Nat.pow_two]
  have z : R.M=b*b := by rw [M,Nat.pow_two]
  suffices R.Δ+R.loss≤14*u*R.B by unfold levelAt;omega
  unfold Δ loss
  rw [k,show 8*u+6-1=8*u+5 by omega,g,z,R.base,e]
  generalize h : u-1=n
  have l : u=n+1 := by omega
  rw [l]
  arith

theorem bigGap {y : Nat → Int} (r : R.Rising y) (h : 5≤R.a) :
    (R.Δ:Int) ≤ y 0 := by
  let u := D/32
  have e : D=32*u := R.div32 h
  have p : 1≤u := by have := R.dPos;omega
  have l := R.base
  have step3 := R.transfer r 3 0 (2*u) (16*u-4) (by decide) (by omega) (by omega)
    (by omega) (R.spanBound e p (j:=2) (by omega) 12 (by omega) (by decide)) (R.levelZero r)
  have step2 := R.transfer r 2 (2*u) (5*u) (18*u-3) (by decide) (by omega) (by omega)
    (by omega) (R.spanBound e p (j:=3) (by omega) 15 (by omega) (by decide)) step3
  have step1 := R.transfer r 1 (5*u) (10*u) (21*u-2) (by decide) (by omega) (by omega)
    (by omega) (R.spanBound e p (j:=5) (by omega) 19 (by omega) (by decide)) step2
  have step0 := R.transfer r 0 (10*u) (14*u) (26*u-1) (by decide) (by omega) (by omega)
    (by omega) (R.spanBound e p (j:=4) (by omega) 25 (by omega) (by decide)) step1
  rw [Nat.zero_mul] at step0
  exact Int.le_trans (R.finalLevel e p) step0
end PowerFamily.Radix
