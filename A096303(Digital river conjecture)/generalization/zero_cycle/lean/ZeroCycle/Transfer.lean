import ZeroCycle.Persistent
namespace ZeroCycle.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem levelWeight (m : Nat) (x : Int) (h : R.levelAt m ≤ x)
    (mx : x < R.levelAt b) :
    (m=0 ∨ 0≤x) ∧ m ≤ R.s x.toNat := by
  have d := R.low
  have q := R.base
  have a := R.Blarge
  have z := R.squareLarge
  unfold levelAt loss at *
  by_cases zero : m=0
  · subst m;omega
  have p := Nat.le_mul_of_pos_left R.B (by omega : 0<m)
  have l : x.toNat/R.B < b := (Nat.div_lt_iff_lt_mul (show 0<R.B from R.pow_pos 3)).mpr (by omega)
  have r : m≤x.toNat/R.B+1 := by
    have e := (Nat.le_div_iff_mul_le (show 0<R.B from R.pow_pos 3)).mpr
      (by rw [Nat.sub_mul,Nat.one_mul];omega : (m-1)*R.B ≤ x.toNat)
    omega
  have t := R.splitDigit x.toNat 3
  change R.s x.toNat=R.s (x.toNat/R.B)+R.s (x.toNat%R.B) at t
  rw [R.small _ l] at t
  by_cases e : m≤x.toNat/R.B
  · omega
  have bnd := Nat.div_add_mod x.toNat R.B
  rw [show x.toNat/R.B=m-1 by omega,Nat.mul_sub,Nat.mul_one,Nat.mul_comm R.B m] at bnd
  have := R.s_pos (x.toNat%R.B) (by omega)
  omega

theorem transfer {y : Nat → Int} (r : R.Rising y) (q m w n : Nat)
    (hq : q≤3) (hw : w≤b) (hn : n≤b) (eq : 2*n+2*(q+1)≤D+2*m)
    (span : 64*(w*R.B) ≤ 64*(m*R.B)+31*(R.M*(n*n)))
    (init : R.levelAt m ≤ y ((q+1)*R.B)) :
    R.levelAt w ≤ y (q*R.B) := by
  have d := R.low
  have ql := R.base
  have limit := Nat.mul_le_mul_right R.B (show q+1≤4 by omega)
  by_cases done : R.levelAt b ≤ y (q*R.B)
  · have := Nat.mul_le_mul_right R.B hw
    unfold levelAt at *
    omega
  have cover (i : Nat) (l : q*R.B ≤ i) (u : i≤(q+1)*R.B) :
      R.levelAt m ≤ y i ∧ y i < R.levelAt b := by
    refine ⟨R.persistent r m u limit init,?_⟩
    by_cases full : R.levelAt b ≤ y i
    · exact (done (R.persistent r b l (Nat.le_trans u limit) full)).elim
    omega
  have group (j : Nat) (hj : j<n) :
      2*y (q*R.B+(j+1)*R.M) + ((R.M:Int)-1)*(2*n-1-2*(j:Int))-2 ≤
        2*y (q*R.B+j*R.M) := by
    have a := R.gainGroup r q j m hq (by omega) (by omega)
    have g := Int.mul_le_mul_of_nonneg_left
      (by omega : 2*n-1-2*(j:Int)≤D-3-2*((q:Int)+j-m))
      (by have := R.squareLarge;omega : 0≤(R.M:Int)-1)
    apply Int.le_trans _ (a ?_)
    · omega
    intro t ht
    have p := Nat.mul_le_mul_right R.M (show j+1≤b by omega)
    rw [Nat.succ_mul,← R.Bmul] at p
    obtain ⟨a,u⟩ := cover (q*R.B+j*R.M+t+1) (by omega) (by rw [Nat.succ_mul];omega)
    exact R.levelWeight m _ a u
  have accum (j : Nat) (hj : j≤n) :
      2*y (q*R.B+j*R.M)+((R.M:Int)-1)*((2*(n:Int)-j)*j)-2*j ≤ 2*y (q*R.B) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a := ih (by omega)
      have g := group j hj
      rw [Int.natCast_succ]
      clear group ih
      generalize R.M=A at *
      arith
  have l := Nat.mul_le_mul_right R.M hn
  rw [← R.Bmul] at l
  have u := R.persistent r m (show q*R.B+n*R.M≤(q+1)*R.B by rw [Nat.succ_mul];omega) limit init
  have g := accum n (by omega)
  rw [show 2*(n:Int)-n=n by omega] at g
  have t : n ≤ n*n := by
    by_cases z : n=0
    · subst n;omega
    exact Nat.le_mul_of_pos_left n (by omega)
  have mx := Nat.mul_le_mul_right (n*n) (by have := R.squareLarge;omega : 96≤R.M)
  have e : ((R.M:Int)-1)*((n:Int)*n) = ((R.M*(n*n):Nat):Int)-((n*n:Nat):Int) := by
    rw [Int.sub_mul,Int.one_mul,Int.natCast_mul,Int.natCast_mul]
  rw [e] at g
  unfold levelAt at *
  omega

end ZeroCycle.Radix
