import PowerFamily.BarrierDigits
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem nearEdge {N x : Nat} (m : Nat) (eq : N=b^m) (mb : N≤R.B)
    (mn : D < N) (hi : x<N) (a : Nat)
    (h : R.EqD x ((N:Int)+1+a)) :
    ∃ r : Nat, r<D ∧ r≤a+1 ∧ R.EqD r ((a:Int)+1) ∧
      R.F x+2*D ≤ N+D*m+1+2*r := by
  obtain ⟨r,l,u⟩ := R.phaseRep ((a:Int)+1)
  have lo : r ≤ a+1 := by
    by_cases v : (a:Int)+1<r
    · have := u.step v;omega
    omega
  let z := N-D+r
  have phase : R.EqD x z := by
    apply h.trans
    obtain ⟨w,e⟩ := u
    exact ⟨1-w,by rw [Int.mul_sub,Int.mul_one];unfold z;omega⟩
  have bnd : x ≤ z := by
    by_cases v : (z:Int)<x
    · have := phase.step v;unfold z at *;omega
    omega
  have zN : z<N := by unfold z;omega
  have f := R.monotone phase bnd (by change z<R.B;omega)
  have t := R.complement m z (by omega)
  rw [← eq,R.small (N-1-z) (by unfold z;have := R.base;omega)] at t
  unfold F at f
  refine ⟨r,l,lo,u,?_⟩
  unfold F
  unfold z at *
  omega

theorem aboveEdge (z a : Nat) (hz : z≤b) (h : R.EqD z ((a:Int)+1))
    (h0 : a=0 → z<b) : R.F z ≤ b+a := by
  have d := R.base
  by_cases w : z<b
  · have l : z≤a+1 := by
      by_cases r : (a:Int)+1<z
      · have := h.step r;omega
      omega
    unfold F;rw [R.small _ w];omega
  rw [show z=b by omega,F,show R.s b=1 by simpa using R.powSum 1]
  omega

theorem belowSquare (x a : Nat) (hx : x<R.M)
    (p : R.EqD x ((R.M:Int)+1+a)) : R.F x ≤ R.M+b+a := by
  have l := R.Mpos
  have d := R.base
  have w := R.Blarge
  obtain ⟨r,hr,u,_,e⟩ := R.nearEdge (N:=R.M) 2 rfl (by omega) (by omega) hx a p
  omega

theorem belowB (t x : Nat) (hx : x<R.B)
    (p : R.EqD x ((R.B:Int)+1+t)) :
    R.F x ≤ R.B+t+b+2+R.s t := by
  have l := R.Mpos
  have d := R.base
  have w := R.Blarge
  obtain ⟨r,hr,u,g,e⟩ := R.nearEdge (N:=R.B) 3 rfl (by omega) (by omega) hx t p
  have q := g.trans ((R.digitPhase t).offset 1)
  by_cases sm : (R.s t:Int)+1<r
  · have := q.step sm;omega
  omega

end PowerFamily.Radix
