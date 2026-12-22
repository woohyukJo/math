import Classification.OctalTrack
import Classification.OctalEnvelopeCheck
namespace Classification.Octal.Envelope

variable {x y z i v q c H : Nat}

theorem sameBlock (le : x≤z) (same : x%7=z%7) (hi : x/512=z/512) :
    x+O.s x≤z+O.s z := by
  have ph : O.EqD (x%512:Nat) (z%512:Nat) := by
    refine ⟨((x/7:Nat):Int)-((z/7:Nat):Int),?_⟩
    change ((_ : Nat):Int)=_+7*_
    omega
  have localBound : x%512+O.s (x%512)≤z%512+O.s (z%512) :=
    O.monotone ph (by omega) (by change _<512;omega)
  have eq (w : Nat) : O.s w=O.s (w/512)+O.s (w%512) := O.splitDigit w 3
  rw [eq x,eq z,hi]
  omega

/-- Among inputs congruent to z only the two block ends matter.
    The next earlier block is too far away even at maximal digit sum. -/
theorem dominates (le : x≤z) (same : x%7=z%7) (small : z<8192) :
    x+O.s x≤score z := by
  have low : prior z≤z := Nat.sub_le _ _
  rw [score,← digEq z (by omega),← digEq (prior z) (by omega)]
  by_cases h : x/512=z/512
  · exact Nat.le_trans (sameBlock le same h) (Nat.le_max_left _ _)
  by_cases t : x/512+1=z/512
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    have prev : prior z=512*(z/512)-7+(z%512)%7 := by unfold prior;omega
    have endBlock : x/512=prior z/512 := by rw [prev];omega
    have label : z%7=prior z%7 := by unfold prior;omega
    exact sameBlock (by rw [prev];omega) (same.trans label) endBlock
  have := (show O.s x≤35 from O.lowDigits 5 _ (by change _<32768;omega))
  omega

theorem attained (z : Nat) (small : z<8192) :
    ∃ x≤z, x%7=z%7 ∧ x+O.s x=score z := by
  have low : prior z≤z := Nat.sub_le _ _
  rw [score,← digEq z (by omega),← digEq (prior z) (by omega)]
  by_cases e : prior z+O.s (prior z)≤z+O.s z
  · exact ⟨z,Nat.le_refl _,rfl,(Nat.max_eq_left e).symm⟩
  have large : 512≤z := by
    by_cases h : z<512
    · rw [show prior z=0 by unfold prior;omega,O.s_zero] at e
      omega
    omega
  exact ⟨prior z,low,by unfold prior;omega,(Nat.max_eq_right (by omega)).symm⟩


theorem boundStepSpec (small : max H v<8192) (le : x≤max H v) (hi : i<4096)
    (ph : phase c 0 i x=q) (step : y+O.s i≤x+O.s x+c) :
    y≤boundStep c H i q v := by
  let z := cut (max H v) c i q
  have h : z≤max H v := Nat.sub_le _ _
  have exactCut : x≤z ∧ x%7=z%7 := by
    unfold z cut
    unfold phase at ph
    omega
  have up := dominates exactCut.1 exactCut.2 (by omega)
  unfold boundStep
  rw [← digEq i (by omega)]
  unfold z at up
  omega

end Classification.Octal.Envelope
