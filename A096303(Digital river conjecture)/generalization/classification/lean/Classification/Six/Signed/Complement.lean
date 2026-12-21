import Classification.Six.Signed.Defs

namespace Classification.Six.Signed

/-- Complement the ascending clock and exchange the signs about −1/2.
    The two branches use complementary clock digits one index apart. -/
theorem complement {h i t : Nat} {w : Int} (eq : i+t+1=6^h) (pos : 0<t) :
    -1-Clock.trial R h 0 i w=step (5*h) 1 0 t (-1-w) := by
  rw [Clock.trial,step]
  by_cases high : 0≤w
  · have cost : R.s (6^h-1-t)+R.s t=5*h := R.complement h t (by change t<6^h;omega)
    rw [show 6^h-1-t=i by omega] at cost
    rw [if_pos high,if_neg (by omega : ¬0≤-1-w),show -1-(-1-w)=w by omega,
      show t-1+1=t by omega]
    omega
  have cost : R.s (6^h-1-(t-1))+R.s (t-1)=5*h :=
    R.complement h (t-1) (by change t-1<6^h;omega)
  rw [show 6^h-1-(t-1)=i+1 by omega] at cost
  rw [if_neg high,if_pos (by omega : 0≤-1-w)]
  change -1-(w+(5*h:Nat)+(0:Nat)-R.s (-1-w).toNat-R.s (i+1))=_
  omega

private theorem powPeriod (t : Nat) : 2^t%5=2^(t%4)%5 := by
  have whole (n : Nat) : 2^(4*n)%5=1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]
  have e := Nat.pow_add 2 (4*(t/4)) (t%4)
  rw [Nat.div_add_mod] at e
  rw [e,Nat.mul_mod,whole,Nat.one_mul,Nat.mod_mod]

theorem phaseOne {h i t : Nat} {w : Int} (hh : 2≤h) (eq : i+t+1=6^h)
    (tag : Rows.Stamp 0 3 i w) : phase 0 t (-1-w)=1 := by
  have div : 4 ∣ 6^h := Nat.dvd_trans (by decide : 4 ∣ 6^2) (Nat.pow_dvd_pow 6 hh)
  have pow := power h
  have code : One.code (36-i%36)=One.code (t%4+1) := by
    unfold One.code
    rw [show (36-i%36)%4=(t%4+1)%4 by omega]
  rw [Rows.Stamp,code] at tag
  have residueEq : ((-1-w-(t:Int)+(0:Nat)+2)%5).toNat=3*One.code (t%4+1)%5 := by
    omega
  have cycle : ∀ r : Fin 4, ((2^r.val%5)*((3*One.code (r.val+1)%5)%5))%5=1 := by
    decide
  rw [phase,residueEq,Nat.mul_mod,powPeriod]
  exact cycle ⟨t%4,by omega⟩

end Classification.Six.Signed
