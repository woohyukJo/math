import Classification.General.RadixCrossGain

/-! A common scale for all rotation groups. The admissible width depends only on the first unit-price offset. This criterion is sufficient and need not hold for every base. -/
namespace Classification.General.Radix
namespace Crossing
open Mass

variable {z : Weight} {b d v n k x y s t j i p m W M U q R a h l : Nat}

noncomputable def widths (o : Orbit b) (D C : Int) (i : Nat) :=
  Timing.span D (Timing.unit o D C i)/2+2

theorem common_scale {o : Orbit b} {D C : Int} {N g : Nat}
    (order : D≤C) (cap : C≤↑((b+2)/3:Nat)) (margin : (Reverse.margin b:Int)≤D+↑(b-1:Nat))
    (run : 1≤N) (peaks : Timing.Peaks o D) (speed : Price.Lines o g)
    (pos : 0<s) (size : 80*s≤k) (large : 12*k≤b)
    (cal : k*60^t≤163^t) (fit : k*t≤b) (pay : C+↑(k*t:Nat)≤↑g)
    (short : Timing.size D C N+2≤58*s) :
    Schedule o D C N (widths o D C) := by
  have eq : Timing.size D C N=Timing.span D C+N+1 := rfl
  apply schedule (by omega) order cap margin run (by omega)
    (by intro i _;unfold widths;omega) peaks speed
  intro i _
  obtain ⟨lo,hi⟩ := Timing.unit_range o order i
  have width : Timing.span D (Timing.unit o D C i)≤Timing.span D C :=
    by unfold Timing.span;omega
  exact simple pos large size (by omega) cal fit (by omega) short (Nat.le_refl _)

theorem gap_of_log (k : Nat) : k*60^(k.log2+1)≤163^(k.log2+1) := by
  have le := Nat.le_of_lt (Nat.lt_log2_self (n:=k))
  have bound := Nat.mul_le_mul_right (60^(k.log2+1)) le
  rw [← Nat.mul_pow] at bound
  exact Nat.le_trans bound (Nat.pow_le_pow_left (by decide) _)

set_option exponentiation.threshold 512 in
theorem example_family (large : 960≤b) :
    Certificate b 2 56 56 0 349 ∧ ¬Timing.Pays b (Inner.heavy 80) 56 0 :=
  improvement (s:=1) (p:=349) (by decide) large (by decide +kernel)
end Crossing

end Classification.General.Radix
