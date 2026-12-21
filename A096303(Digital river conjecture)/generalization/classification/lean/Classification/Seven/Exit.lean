import Classification.Seven.Advance

namespace Classification.Seven

variable {c i x E : Nat}

/-- A common target lemma at coefficients 1 and 2, for the
    allowed phase pairs. Targets can be any multiple of 49. -/
theorem exit {i x : Nat} (mode : Mode c) (tag : Tagged c 0 i x) (align : 49 ∣ E)
    (time : i≤E) (start : i+1≤x+c) :
    ∃ j y, j≤E ∧ E≤y ∧ Path c i x j y := by
  by_cases done : E≤x
  · exact ⟨i,x,time,done,.refl _ _⟩
  have strict : i+1<x+c := by
    by_cases eq : i+1=x+c
    · unfold Tagged phase at tag;omega
    omega
  have below : i≤x := by unfold Mode at mode;omega
  let C := 49*(i/49)
  have div : 49 ∣ C := Nat.dvd_mul_right _ _
  have fit : C≤i ∧ i<C+49 := by unfold C;omega
  have size : C+49≤E := by omega
  have t := Nat.add_sub_of_le fit.1
  have v := Nat.add_sub_of_le (by omega : C≤x)
  have ph := Tagged.shift (C:=C) (c:=c) (i:=i-C) (x:=x-C) (by rw [t,v];exact tag)
  have r := start49 mode div ph (by omega) (by omega)
  unfold Reaches49 at r
  rw [t,v] at r
  obtain ⟨j,y,b,up,p⟩ := r
  obtain ⟨k,z,lim,high,q⟩ := attain mode (p.tag tag) align
    (Nat.dvd_add div (Nat.dvd_refl _)) b up (by omega)
  exact ⟨k,z,lim,high,p.trans q⟩

end Classification.Seven
