import PowerFamily.SmallForward
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem sumOneSmall (x : Nat) (h : x<R.M) (s1 : R.s x=1) : x=1 ∨ x=b := by
  have a := Nat.mod_lt x R.pos
  have e := Nat.div_add_mod x b
  have l : x/b<b := (Nat.div_lt_iff_lt_mul R.pos).mpr (by
    rw [← Nat.pow_two];exact h)
  have t := R.s_div x
  rw [R.small _ l] at t
  have := Nat.zero_le (x/b)
  by_cases z : x/b=0
  · rw [z,Nat.mul_zero] at e
    omega
  rw [show x/b=1 by omega,Nat.mul_one] at e
  omega

theorem squareCost (i : Nat) (h : R.M<i) (l : i<R.B) :
    2 ≤ R.s i ∧ (R.s i=2 → i=R.M+1 ∨ i=R.M+b ∨ i=2*R.M) := by
  have m := R.Mpos
  have pm : 0<R.M := R.pow_pos 2
  rw [R.Bmul] at l
  let q := i/R.M
  let r := i%R.M
  have hq : q<b := (Nat.div_lt_iff_lt_mul pm).mpr l
  have hr : r<R.M := Nat.mod_lt _ pm
  have eq : i=q*R.M+r := by unfold q r; rw [Nat.mul_comm,Nat.div_add_mod]
  have s := R.prefixSum q 2 r hr
  change R.s (q*R.M+r)=_ at s
  rw [← eq,R.small q hq] at s
  have u : 1 ≤ q := (Nat.le_div_iff_mul_le pm).mpr (by rw [Nat.one_mul];omega)
  by_cases a : q=1
  · rw [a,Nat.one_mul] at eq
    have := R.s_pos r (by omega)
    have := R.sumOneSmall r hr
    omega
  by_cases c : q=2
  · rw [c] at eq
    by_cases z : r=0
    · omega
    have := R.s_pos r (by omega)
    omega
  omega

theorem squareBound {x : Nat} (h : x≤R.M+b) : R.s x ≤ 2*D := by
  exact R.seedDigits x (by have := R.base;have := R.low;omega)

theorem squareMove {i x : Nat} (l : R.M < i) (h : i<R.B)
    (p : R.EqD x i) (u : x≤R.M+b) (exception : R.s i=2 → x<R.M+b) :
    R.F x+1 ≤ R.M+b+R.s i := by
  have t := R.squareCost i l h
  have z := p.trans (R.digitPhase i)
  by_cases g : x<R.M
  · have m : R.EqD x ((R.M:Int)+1+((R.s i-2:Nat):Int)) := by
      obtain ⟨r,a⟩ := z
      obtain ⟨k,e⟩ := R.Mphase
      exact ⟨r-k,by rw [Int.mul_sub (D:Int) r k];omega⟩
    have := R.belowSquare x (R.s i-2) g m
    omega
  let v := x-R.M
  have e : R.EqD v (((R.s i-2:Nat):Int)+1) := by
    have a := z.sub R.Mphase
    rw [show (x:Int)-R.M=v by unfold v;omega,
      show (R.s i:Int)-1=((R.s i-2:Nat):Int)+1 by omega] at a
    exact a
  have a := R.aboveEdge v (R.s i-2) (by unfold v;omega) e
    (by intro q;have := exception (by omega);unfold v;omega)
  have m := R.oneAboveM (x:=v) (by have := R.Mpos;unfold v;omega)
  rw [show R.M+v=x by unfold v;omega] at m
  unfold F v at *
  omega

theorem squareZero {x : Nat} (hx : x+D ≤ R.M) (p : R.EqD x R.M) :
    R.F x ≤ R.M+1 := by
  have u := R.Mpos
  have l := R.base
  have q : R.EqD x (R.M-D:Nat) := by
    obtain ⟨t,e⟩ := p
    exact ⟨t+1,by rw [Int.mul_add,Int.mul_one];omega⟩
  have a := R.monotone q (by omega) (by change _<R.B;have := R.Blarge;omega)
  have c := R.complement 2 (R.M-D) (by change _<R.M;have := R.low;omega)
  change R.s (R.M-1-(R.M-D))+_=D*2 at c
  rw [show R.M-1-(R.M-D)=D-1 by have := R.low;omega,R.small _ (by omega)] at c
  unfold F at *
  omega

end PowerFamily.Radix
