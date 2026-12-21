import Classification.Six.Advance

namespace Classification.Six

variable {a c i x E : Nat}

/-- A common target lemma at coefficients 1, 2 and 3, for the
    allowed phase pairs. Targets can be any multiple of 36. -/
theorem exit {i x : Nat} (mode : Mode a c) (tag : Tagged a c 0 i x) (align : 36 ∣ E)
    (time : i≤E) (start : i+1≤x+c) :
    ∃ j y, j≤E ∧ E≤y ∧ Path c i x j y := by
  by_cases done : E≤x
  · exact ⟨i,x,time,done,.refl _ _⟩
  have strict : i+1<x+c := by
    by_cases eq : i+1=x+c
    · unfold Tagged phase side at tag
      split at tag <;> omega
    omega
  by_cases below : x<i
  · have h : c=3 ∧ x+1=i := by unfold Mode at mode;omega
    have cost := R.nextDigit x
    rw [h.2] at cost
    let v := x+R.s x+c-R.s i
    have step : v+R.s i=x+R.s x+c := by unfold v;omega
    have high : i+1≤v := by unfold v;omega
    by_cases stop : i=E
    · subst i
      have := tag.1
      have : 2 ∣ E := Nat.dvd_trans (by decide : 2 ∣ 36) align
      unfold Mode at mode
      unfold Tagged phase side at tag
      rw [if_pos (by omega : E%2=0)] at tag
      omega
    obtain ⟨j,y,t,big,p⟩ := exit mode (tag.next step) align (by omega) (by omega)
    exact ⟨j,y,t,big,.step step p⟩
  let C := 36*(i/36)
  have div : 36 ∣ C := Nat.dvd_mul_right _ _
  have fit : C≤i ∧ i<C+36 := by unfold C;omega
  have size : C+36≤E := by omega
  have t := Nat.add_sub_of_le fit.1
  have v := Nat.add_sub_of_le (by omega : C≤x)
  have ph := Tagged.shift (a:=a) (c:=c) (i:=i-C) (x:=x-C) div (by rw [t,v];exact tag)
  have r := start36 mode div ph (by omega) (by omega)
  unfold Reaches36 at r
  rw [t,v] at r
  obtain ⟨j,y,b,up,p⟩ := r
  obtain ⟨k,z,lim,high,q⟩ := attain mode (p.tag tag) align
    (Nat.dvd_add div (Nat.dvd_refl _)) b up (by omega)
  exact ⟨k,z,lim,high,p.trans q⟩
termination_by E-i
decreasing_by omega

end Classification.Six
