import Classification.Six.Signed.Reverse

namespace Classification.Six.Signed

theorem pivotSeed : R.Rev 1 1295 (6^11) false := by
  have g : R.Rev 1 1295 (6^4+6^10) false :=
    R.powPivot (L:=36) 4 (by decide) (by decide) twoSharp
  exact R.revMono g (by decide) (by decide) (by decide)

def anchor : Nat := (6^259-1)/5

set_option exponentiation.threshold 259 in
/-- Two power pivots leave only coefficient seven at floor 36. -/
theorem anchorBound : R.Rev 5 (5*anchor+60) (5*anchor+anchor/2) false := by
  have inner : R.Rev 6 1300 (6^4+6^138) false :=
    R.powPivot (L:=36) 4 (by decide) (by decide) sevenSharp
  have outer : R.Rev 5 (5*anchor+60) (6^259+(6^4+6^138)) false :=
    R.powPivot (L:=1300) 259 (by decide) (by decide) inner
  exact R.revMono outer (by decide) (by decide) (by decide)

set_option exponentiation.threshold 259 in
/-- At subsequent scales the pivot 5·6^a raises the coefficient to
    ten. The unrestricted reverse estimate fits the remaining half. -/
theorem largeBound {a : Nat} (ha : anchor≤a) :
    R.Rev 5 (5*6^a+60) (5*6^a+6^a/2) false := by
  have big : 10≤a := Nat.le_trans (by decide : 10≤anchor) ha
  have exponent : R.b^R.B≤a := Nat.le_trans (by decide : R.b^R.B≤anchor) ha
  obtain ⟨V,half,bound⟩ := R.unphasedExp a exponent
  change 2*V≤6^a at half
  change R.Rev 10 (5*a+10) V false at bound
  have value : R.s (5*6^a)=5 := by
    have e : R.s (5*6^a+0)=R.s 5+R.s 0 := R.prefixSum 5 a _ (R.pow_pos _)
    simpa only [Nat.add_zero,R.s_zero,R.small 5 (by decide)] using e
  apply R.pivotRev (P:=5*6^a) (L:=5*a+10) (by omega)
  · intro x hx
    have lim : x<6^(a+1) := by rw [Nat.pow_succ];omega
    have : R.s x≤5*(a+1) := R.lowDigits (a+1) x lim
    unfold ZeroCycle.Short.Radix.F
    omega
  rw [value]
  exact R.revMono bound (by decide) (Nat.le_refl _) (by omega)

end Classification.Six.Signed
