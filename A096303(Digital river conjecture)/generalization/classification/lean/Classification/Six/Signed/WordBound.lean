import Classification.Six.Signed.Interior
import Classification.Six.Lag
import Classification.Six.Late

namespace Classification.Six.Signed

/-- The final suffix starts at 29 copies of 6^(k−1). After removing
    this common prefix, strict lag gives the one-third bound. -/
theorem firstGap {k i x y : Nat} (hk : 259≤k) (low : x≤15*k)
    (p : Lag i x (5*6^k) y) : y+3*6^(k-2)≤5*6^k := by
  let B := 29*6^(k-1)
  have big : 300*(k-1)+600<6^(k-1) := Reverse.growth R _ (by omega)
  have eq : 5*6^k=B+6^(k-1) := by
    have h : 6^k=6*6^(k-1) := by rw [← Nat.pow_succ',show (k-1).succ=k by omega]
    unfold B;omega
  have step : 6^(k-1)=6*6^(k-2) := by rw [← Nat.pow_succ',show (k-2).succ=k-1 by omega]
  by_cases below : y<B
  · omega
  rw [eq] at p
  have segment : ∃ t v, B≤t ∧ v≤B+5*(k-1)+20 ∧ Lag t v (B+6^(k-1)) y := by
    by_cases late : B≤i
    · exact ⟨i,x,late,by unfold B;omega,p⟩
    obtain ⟨z,_,r,h⟩ := p.cut (by omega : i≤B) (by omega)
    exact ⟨B,z,Nat.le_refl _,by omega,r⟩
  obtain ⟨t,v,start,small,r⟩ := segment
  obtain ⟨a,b,h,q⟩ := Six.strip (by omega : 1≤k-1) (Nat.dvd_mul_left _ 29)
    (by omega) start small r (Nat.le_refl _) (by omega)
  rw [Nat.add_sub_cancel_left] at q
  have := Six.third (by omega) h q
  omega

/-- Later entries use the peak bound inside the next larger power.
    No endpoint estimate for that larger power is required. -/
theorem lateWord {k i x y : Nat} (hk : 259≤k) (low : x≤15*k)
    (later : 6^(k/4)≤i) (p : Lag i x (5*6^k) y) : y≤6^(k/10) := by
  have large : 300*(k/20)+600<6^(k/20) := Reverse.growth R _ (by omega)
  have fit := heightFit (k/20)
  have time : 5*6^k≤6^(k+1) := by rw [Nat.pow_succ];omega
  have b := Six.late (by unfold Kind;decide : Kind 1 0) (by decide : 1≤0+0+1)
    (by omega : 2≤k/20) (by omega : 2*height (k/20)+1≤k/4)
    (by omega) later time (by omega) p.tag p.track
  have : 2*6^(height (k/20))<6^(k/10) := R.double (by omega : height (k/20)<k/10)
  omega

end Classification.Six.Signed
