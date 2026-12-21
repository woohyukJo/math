import Classification.LastRow

namespace Classification.Reverse
open ZeroCycle.Short
variable (R : Radix)
local notation "b" => R.b
local notation "D" => R.D

theorem growth (t : Nat) (ht : 5≤t) : 300*t+600<b^t := by
  have g := R.linearGrowth (t-2) (by omega)
  have m := Nat.mul_le_mul (show 6≤b from R.large) R.large
  rw [← Nat.pow_two b] at m
  have w := Nat.mul_le_mul m (Nat.le_of_lt g)
  rw [← Nat.pow_add,show 2+(t-2)=t by omega] at w
  omega

/-- Raise the coefficient by one while multiplying the exponent by four.
    Here the coefficient is allowed to be arbitrarily large but fixed. -/
theorem raise {u H C : Nat} (hu : 5≤u) (hc : C+2≤u)
    (r : R.Rev C H (b^u) false) : R.Rev (C+1:Nat) H (b^(4*u)) false := by
  apply R.boost (u:=u) (j:=3*u) (by omega) (by omega) (by omega)
  · rw [Nat.mul_left_comm D 3]
    have := Nat.le_mul_of_pos_left u R.dPos
    omega
  · rw [show 4*u-3*u=u by omega]
    have := growth R u hu
    have := Nat.mul_le_mul_right (4*u) R.maxD
    omega
  rw [show ((C+1:Nat):Int)-1=(C:Int) by omega]
  exact r

/-- Uniform comparison for starts bounded by one power, with a loss
    of one digit. The induction raises the coefficient twice at a
    smaller scale before pivoting around the original power. -/
theorem powerBound (C : Nat) : ∃ T, ∀ t≥T, R.Rev C (b^t) (b^(t+1)) false := by
  induction C with
  | zero =>
    refine ⟨b^R.B,?_⟩
    intro t ht
    obtain ⟨V,lim,g⟩ := R.unphasedExp t ht
    have := R.low
    have := R.double (by omega : t<t+1)
    have pivot := R.powPivot (C:=0) (H:=b^t) (L:=D*t+2*D) (U:=V) t
      (by omega) (by omega) (R.revMono g (by omega) (by omega) (by omega))
    exact R.revMono pivot (by omega) (by omega) (by omega)
  | succ C ih =>
    obtain ⟨T,hT⟩ := ih
    refine ⟨16*(T+C+8),?_⟩
    intro t ht
    let s := t/16-1
    have l : T+C+7≤s := by unfold s;omega
    have u : 16*(s+1)≤t ∧ t<16*(s+2) := by unfold s;omega
    have small : D*t+(C+1)≤b^s := by
      have := growth R s (by omega)
      have := Nat.mul_le_mul_right t R.maxD
      omega
    have r := raise R (by omega) (by omega) (hT s (by omega))
    have rr := raise R (by omega) (by omega) r
    have lim : b^(4*(4*(s+1)))≤b^t := R.pow_mono (by omega)
    have cap : R.Rev (((C+1:Nat):Int)+1) (b^s) (b^t) false :=
      R.revMono rr (by omega) (by omega) lim
    have pivot := R.powPivot (C:=(C+1:Nat)) (H:=b^t) t (by omega) (by omega) cap
    have := R.double (by omega : t<t+1)
    exact R.revMono pivot (by omega) (by omega) (by omega)

end Classification.Reverse
