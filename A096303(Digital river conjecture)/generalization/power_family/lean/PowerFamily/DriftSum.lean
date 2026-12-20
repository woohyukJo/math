import PowerFamily.Bar
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def digitsFloor (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => digitsFloor m n + (m+n)/D

theorem shiftFloor (m n : Nat) : R.digitsFloor (m+1) n + m/D =
    R.digitsFloor m n + (m+n)/D := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digitsFloor,digitsFloor,show m+1+n=m+(n+1) by omega]
    omega

theorem onePeriod (m : Nat) : R.digitsFloor m D=m := by
  have p := R.dPos
  induction m with
  | zero =>
    have aux (n : Nat) (h : n≤D) : R.digitsFloor 0 n=0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [digitsFloor,ih (by omega),Nat.zero_add,Nat.zero_add,Nat.div_eq_of_lt h]
    exact aux D (by omega)
  | succ m ih =>
    have a := R.shiftFloor m D
    rw [Nat.add_div_right m p] at a
    omega

theorem driftRow (v : Nat → Nat) (t m : Nat) (hm : m≤D+4)
    (h : ∀ j<b, v (t+j)+D ≤ v (t+j+1)+1+D*((m+j)/D)) :
    v t + D*b ≤ v (t+b)+b+D*(m+2) := by
  have aux (n : Nat) (hn : n ≤ b) :
      v t+D*n ≤ v (t+n)+n + D*R.digitsFloor m n := by
    induction n with
    | zero => simp [digitsFloor]
    | succ n ih =>
      have a := ih (by omega)
      have t' := h n hn
      rw [digitsFloor,Nat.mul_succ,Nat.mul_add D (R.digitsFloor m n),← Nat.add_assoc t n 1]
      omega
  have u := aux b (by omega)
  have e : R.digitsFloor m b ≤ m+2 := by
    rw [R.base,digitsFloor,R.onePeriod]
    have d : (m+D)/D < 3 := (Nat.div_lt_iff_lt_mul R.dPos).mpr (by have := R.low;omega)
    omega
  have := Nat.mul_le_mul_left D e
  omega

theorem driftGroup (v : Nat → Nat) (q : Nat) (hq : q≤4)
    (h : ∀ i<5*R.M, v i+D ≤ v (i+1)+1+D*(R.s i/D)) :
    2*v (q*R.M)+2*D*R.M ≤ 2*v ((q+1)*R.M)+2*R.M+D*(2*(q+2)*b+D*b) := by
  have row (r : Nat) (hr : r<b) :
      v (q*R.M+r*b) + D*b ≤ v (q*R.M+r*b+b)+b+D*(q+r+2) := by
    refine R.driftRow v _ _ (by have := R.base;omega) ?_
    intro j hj
    have w : r*b+j < R.M := by
      have t := Nat.mul_le_mul_right b hr
      rw [Nat.succ_mul] at t
      unfold M;rw [Nat.pow_two];omega
    have l := Nat.mul_le_mul_right R.M hq
    have t := h (q*R.M+r*b+j) (by omega)
    have u := R.prefixSum q 2 (r*b+j) w
    rw [R.small q (by have := R.large;omega),Nat.mul_comm r b,R.digit r j hj,R.small _ hr,
      Nat.mul_comm b r,← Nat.add_assoc,← Nat.add_assoc] at u
    change R.s (q*R.M+r*b+j)=_ at u
    rwa [u] at t
  have acc (r : Nat) (hr : r≤b) :
      2*v (q*R.M)+2*D*(r*b) ≤ 2*v (q*R.M+r*b)+2*(r*b)+D*(2*(q+2)*r+(r-1)*r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have t := row r hr
      have u := ih (by omega)
      rw [Nat.succ_mul r b,← Nat.add_assoc (q*R.M),Nat.add_sub_cancel]
      by_cases l : r = 0
      · subst r;arith
      have m : (r-1)*r+r=r*r := by
        rw [← Nat.succ_mul,show (r-1).succ=r by omega]
      have := congrArg (fun i => D*i) m
      dsimp only at this
      arith
  have e := acc b (by omega)
  rw [show b*b=R.M from (Nat.pow_two b).symm, show b-1=D by rw [R.base,Nat.add_sub_cancel]] at e
  rw [Nat.succ_mul q R.M]
  exact e

end PowerFamily.Radix
