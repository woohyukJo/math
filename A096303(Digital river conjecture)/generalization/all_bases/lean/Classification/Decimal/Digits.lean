import Classification.Decimal.Scale

namespace Classification.Decimal.Scale

variable (s : Scale) {i z : Nat}

private theorem between {t u : Nat} (lt : t+1<u) : 10*10^t≤10^u := by
  rw [← Nat.pow_succ']
  exact D.pow_mono (Nat.le_of_lt lt)

theorem xRoom : s.X+10^s.a≤10^s.h := by
  have := between s.fit
  unfold X;omega

theorem yRoom : s.Y+10^s.b≤10^s.h := by
  have := s.xRoom
  have := between s.gap'
  unfold Y;omega

theorem zRoom : s.Z+10^s.n≤10^s.h := by
  have := s.yRoom
  have := between s.gap
  unfold Z;omega

private theorem fieldRoom (hi : i≤2000) (hz : z<100000) :
    s.C*10^(s.l+5)+i*s.W+z<10^s.n := by
  have := Nat.mul_le_mul_right s.W hi
  have := s.room
  omega

theorem valSmall (hi : i≤2000) (hz : z<100000) : s.val i z<10^s.h := by
  have := s.fieldRoom hi hz
  have := s.zRoom
  unfold val A;omega

/-- The three fixed high digits contribute seven. The variable
    prefix C contributes W-9 and each lower field fits separately. -/
theorem valDigits (hi : i≤2000) (hz : z<100000) :
    D.s (s.val i z)+2=s.W+dig (9*i)+dig z := by
  have join (q n y : Nat) (hy : y<10^n) :
      D.s (q*10^n+y)=D.s q+D.s y := D.prefixSum _ _ _ hy
  have small : z<10^s.l :=
    Nat.lt_of_lt_of_le hz (show 100000≤10^s.l from D.pow_mono s.low)
  have sum : i*s.W=9*i*10^s.l := by
    rw [s.wide,Nat.mul_comm 9 i,Nat.mul_assoc]
  have tiny : i*s.W+z<10^(s.l+5) := by
    have bound := Nat.mul_le_mul_right (10^s.l) (show 9*i≤18000 by omega)
    have := (show 0<10^s.l from D.pow_pos _)
    rw [sum,Nat.pow_add];omega
  have tail : s.C*10^(s.l+5)+(i*s.W+z)<10^s.n := by
    rw [← Nat.add_assoc];exact s.fieldRoom hi hz
  have b : 4*10^s.n+(s.C*10^(s.l+5)+(i*s.W+z))<10^s.b := by
    have := between s.gap
    omega
  have a : 2*10^s.b+(4*10^s.n+(s.C*10^(s.l+5)+(i*s.W+z)))<10^s.a := by
    have := between s.gap'
    omega
  have id : s.val i z=1*10^s.a+(2*10^s.b+(4*10^s.n+(s.C*10^(s.l+5)+(i*s.W+z)))) := by
    unfold val A Z Y X;omega
  rw [id,join _ _ _ a,join _ _ _ b,join _ _ _ tail,join _ _ _ tiny,
      sum,join _ _ _ small,D.small 1 (by decide),D.small 2 (by decide),D.small 4 (by decide),
      digEq (9*i) (by omega),digEq z hz]
  have := s.cost
  omega

end Classification.Decimal.Scale
