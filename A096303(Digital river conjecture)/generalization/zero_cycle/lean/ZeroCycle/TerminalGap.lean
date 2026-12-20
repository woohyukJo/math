import ZeroCycle.Level
namespace ZeroCycle.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem spanBound {u z m w n j : Nat} (e : b≤34*u+2*z)
    (step : 2*w≤2*m+j) (h : 32*(j*(34*u+2*z))≤31*(n*n)) :
    64*(w*R.B)≤64*(m*R.B)+31*(R.M*(n*n)) := by
  have a := Nat.mul_le_mul_right R.B step
  have t := Nat.mul_le_mul_left j e
  have l := Nat.mul_le_mul_left R.M (Nat.le_trans (Nat.mul_le_mul_left 32 t) h)
  rw [Nat.mul_left_comm R.M 32,Nat.mul_left_comm R.M j,Nat.mul_comm R.M b,
      ← R.Bmul,Nat.mul_left_comm R.M 31] at l
  rw [Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc 2] at a
  omega

theorem finalLevel (bound : 32≤D) : R.Δ ≤ R.levelAt R.p₀ := by
  have d := bound
  have a : 2*(R.p₀-1)≤D := by unfold p₀ k₀;omega
  have q := Nat.mul_le_mul_left D a
  rw [Nat.mul_left_comm D 2] at q
  have f := Nat.mul_le_mul_right b q
  have e : 2*D*(R.p₀-1)*b≤D*D*b := by rw [Nat.mul_assoc 2];exact f
  have l := Nat.mul_le_mul_right b d
  have u : D*R.M=D*D*b+D*b := by
    rw [M,Nat.pow_two,← Nat.mul_assoc,← Nat.add_mul,show D*b=D*D+D by rw [R.base,Nat.mul_succ]]
  suffices R.Δ+R.loss≤R.p₀*R.B by unfold levelAt;omega
  have g : R.p₀*R.B=D*(R.p₀-1)*R.M+D*R.M+R.p₀*R.M := by
    rw [R.Bmul,Nat.mul_left_comm,show b*(R.p₀*R.M)=D*(R.p₀*R.M)+R.p₀*R.M by rw [R.base,Nat.succ_mul],
        ← Nat.mul_assoc D,← Nat.add_mul (D*(R.p₀-1)),show D*(R.p₀-1)+D=D*R.p₀ by rw [← Nat.mul_succ,
          show (R.p₀-1).succ=R.p₀ by unfold p₀;omega]]
  have f' : R.M≤R.p₀*R.M := Nat.le_mul_of_pos_left _ (by unfold p₀;omega)
  unfold Δ loss
  rw [g,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_left_comm _ 2,← Nat.mul_assoc 2,
      ← Nat.mul_assoc 2]
  have := R.large
  omega

theorem terminalGap {y : Nat → Int} (r : R.Rising y) : (R.Δ:Int)≤y 0 := by
  by_cases small : D<32
  · exact R.smallGap r small
  let u := D/32
  let z := (D%32)/2
  have e : 32*u+2*z≤D ∧ D≤32*u+2*z+1 ∧ z≤15 := by unfold u z;omega
  have p : 1≤u := by have := R.minD;unfold u;omega
  have l := R.base
  have ub : b≤34*u+2*z := by omega
  have mix : z*u=u*z := Nat.mul_comm z u
  have step3 := R.transfer r 3 0 (2*u) (12*u+z) (by decide) (by omega) (by omega) (by omega)
    (R.spanBound ub (j:=4*u) (by omega) (by simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm u,Nat.mul_left_comm z,mix];omega)) (R.levelZero r)
  have step2 := R.transfer r 2 (2*u) (5*u) (15*u+z) (by decide) (by omega) (by omega) (by omega)
    (R.spanBound ub (j:=6*u) (by omega) (by simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm u,Nat.mul_left_comm z,mix];omega)) step3
  have step1 := R.transfer r 1 (5*u) (10*u) (19*u+z) (by decide) (by omega) (by omega) (by omega)
    (R.spanBound ub (j:=10*u) (by omega) (by simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm u,Nat.mul_left_comm z,mix];omega)) step2
  have k : 2*R.p₀≤28*u+z := by unfold p₀ k₀;omega
  have t : z≤15*u := by omega
  have t1 := Nat.mul_le_mul_right u t
  rw [Nat.mul_comm z u,Nat.mul_assoc] at t1
  have t2 := Nat.mul_le_mul t t
  rw [Nat.mul_assoc 15 u,Nat.mul_left_comm u 15] at t2
  have v : 32*((8*u+z)*(34*u+2*z))≤31*((25*u+z)*(25*u+z)) := by simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm u,Nat.mul_left_comm z,mix];omega
  have step0 := R.transfer r 0 (10*u) R.p₀ (25*u+z) (by decide) (by unfold p₀ k₀;omega)
    (by omega) (by omega) (R.spanBound ub (j:=8*u+z) (by omega) v) step1
  rw [Nat.zero_mul] at step0
  exact Int.le_trans (R.finalLevel (by omega)) step0
end ZeroCycle.Radix
