import Classification.Six.Rows.Advance
import Classification.Six.Rows.Walk

namespace Classification.Six.Rows
open Clock

/-- Leave at least four units for rounding and the first two clocks. -/
private theorem earlyDigits {h x : Nat} (hh : 96≤h) (small : x≤6*h) :
    2*R.s x+4≤h := by
  have size : 300*(h/11)+600<6^(h/11) := Reverse.growth R _ (by omega)
  have : R.s x≤5*(h/11) := R.lowDigits (h/11) x (by change x<6^(h/11);omega)
  omega

theorem start {h c p : Nat} {f : Nat → Nat} {w : Int}
    (s : Sort.Scale h f) (g : State h f c p 0 w) (small : w.toNat≤6*h) :
    ∃ i x : Nat, i≤2 ∧ (i=2 → 3*h≤x) ∧ x≤6*h ∧ State h f c p i x ∧ Walk h c 0 w i x := by
  by_cases pos : 0≤w
  · refine ⟨0,w.toNat,by decide,by omega,small,?_⟩
    rw [Int.toNat_of_nonneg pos]
    exact ⟨g,Walk.refl _ _ _ _⟩
  have hh := s.big
  have hc := g.coeff
  have room : 300*h+600<6^h := Reverse.growth R _ (by omega)
  have low := g.floor
  have bound := s.high (6^h-1-0)
  have cost := earlyDigits hh (by omega : (-1-w).toNat≤6*h)
  let z := trial R h c 0 w
  have eq : z=w+(5*h:Nat)+c-R.s (-1-w).toNat-1 := by
    unfold z
    rw [trial,if_neg pos,show R.s (0+1)=1 from R.small _ R.nontriv]
    rfl
  have first : State h f c p 1 z :=
    advance s g (by omega) (by change z<((6^h:Nat):Int);omega)
  have step : Walk h c 0 w 1 z := move s g (by omega)
  by_cases good : 0≤z
  · refine ⟨1,z.toNat,by decide,by omega,by omega,?_⟩
    rw [Int.toNat_of_nonneg good]
    exact ⟨first,step⟩
  have fee := earlyDigits hh (by omega : (-1-z).toNat≤6*h)
  let y := trial R h c 1 z
  have out : y=z+(5*h:Nat)+c-R.s (-1-z).toNat-2 := by
    unfold y
    rw [trial,if_neg good,show R.s (1+1)=2 from R.small 2 (by decide)]
    rfl
  have high : ((3*h:Nat):Int)≤y := by omega
  refine ⟨2,y.toNat,by decide,by omega,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0≤y)]
  exact ⟨advance s first (by omega) (by change y<((6^h:Nat):Int);omega),
    step.trans (move s first (by omega))⟩

end Classification.Six.Rows
