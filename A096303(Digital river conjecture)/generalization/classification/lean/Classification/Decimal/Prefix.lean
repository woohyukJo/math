import Classification.Decimal.Scale

namespace Classification.Decimal.Scale

variable (s : Scale) {z : Nat}

theorem nLow : 100000≤10^s.n := by
  have := s.room
  omega

theorem bLow : 100000≤10^s.b :=
  Nat.le_trans s.nLow (D.pow_mono (by have := s.gap;omega : s.n≤s.b))

theorem aLow : 100000≤10^s.a :=
  Nat.le_trans s.bLow (D.pow_mono (by have := s.gap';omega : s.b≤s.a))

private theorem lead {m q t : Nat} (hq : q<10) (ht : t<10^m) :
    D.s (q*10^m+t)=q+D.s t := by
  have e : D.s (q*10^m+t)=D.s q+D.s t := D.prefixSum q m t ht
  rw [e,D.small _ hq]

private theorem xTail {t : Nat} (ht : t<10^s.a) : D.s (s.X+t)=1+D.s t := by
  simpa only [Nat.one_mul,X] using (lead (by decide : 1<10) ht)

private theorem yTail {t : Nat} (ht : t<10^s.b) : D.s (s.Y+t)=3+D.s t := by
  have l : 10^(s.b+1)≤10^s.a := D.pow_mono (Nat.le_of_lt s.gap')
  rw [Nat.pow_succ] at l
  rw [Y,Nat.add_assoc,s.xTail (by omega),lead (by decide : 2<10) ht]
  omega

theorem xPlus (hz : z<100000) : D.s (s.X+z)=1+dig z := by
  rw [s.xTail (Nat.lt_of_lt_of_le hz s.aLow),digEq z hz]

theorem yPlus (hz : z<100000) : D.s (s.Y+z)=3+dig z := by
  rw [s.yTail (Nat.lt_of_lt_of_le hz s.bLow),digEq z hz]

theorem zPlus (hz : z<100000) : D.s (s.Z+z)=7+dig z := by
  have l : 10^(s.n+1)≤10^s.b := D.pow_mono (Nat.le_of_lt s.gap)
  rw [Nat.pow_succ] at l
  have h := Nat.lt_of_lt_of_le hz s.nLow
  rw [Z,Nat.add_assoc,s.yTail (by omega),lead (by decide : 4<10) h,digEq z hz]
  omega

/-- A borrow from a nonzero leading digit complements the suffix. -/
private theorem borrow {m q : Nat} (hq : q<10) (h : z<10^m) :
    D.s ((q+1)*10^m-1-z)+D.s z=9*m+q := by
  have e : D.s (10^m-1-z)+D.s z=9*m := D.complement m z h
  rw [Nat.succ_mul q,show q*10^m+10^m-1-z=q*10^m+(10^m-1-z) by omega,
    lead hq (by omega : 10^m-1-z<10^m)]
  omega

theorem xMinus (hz : z<100000) : D.s (s.X-1-z)+dig z=9*s.a := by
  rw [← digEq z hz]
  exact D.complement s.a z (Nat.lt_of_lt_of_le hz s.aLow)

theorem yMinus (hz : z<100000) : D.s (s.Y-1-z)+dig z=9*s.b+2 := by
  have l : 10^(s.b+1)≤10^s.a := D.pow_mono (Nat.le_of_lt s.gap')
  rw [Nat.pow_succ] at l
  have h := Nat.lt_of_lt_of_le hz s.bLow
  have e : D.s (2*10^s.b-1-z)+D.s z=9*s.b+1 := borrow (by decide : 1<10) h
  rw [Y,show s.X+2*10^s.b-1-z=s.X+(2*10^s.b-1-z) by omega,
    s.xTail (by omega),← digEq z hz]
  omega

theorem zMinus (hz : z<100000) : D.s (s.Z-1-z)+dig z=9*s.n+6 := by
  have l : 10^(s.n+1)≤10^s.b := D.pow_mono (Nat.le_of_lt s.gap)
  rw [Nat.pow_succ] at l
  have h := Nat.lt_of_lt_of_le hz s.nLow
  have e : D.s (4*10^s.n-1-z)+D.s z=9*s.n+3 := borrow (by decide : 3<10) h
  rw [Z,show s.Y+4*10^s.n-1-z=s.Y+(4*10^s.n-1-z) by omega,
    s.yTail (by omega),← digEq z hz]
  omega

end Classification.Decimal.Scale
