import Classification.Decimal.Front.Dip

namespace Classification.Decimal.Ascend

/-- After a loss across the tens boundary, the following lower
    bounds (relative to the old tens digit) force a return by clock 12.
    At clock 11 the preceding output is odd, so it cannot be 10. -/
private theorem regain {q i x : Nat} (hq : q<9)
    (time : 10*q+8≤i ∧ i≤10*q+11) (small : x<10*q+10)
    (floor : (i=10*q+8 → 10*q+6≤x) ∧ (i=10*q+9 → 10*q+5≤x) ∧
      (i=10*q+10 → 10*q+3≤x) ∧ (i=10*q+11 → 10*q+7≤x)) :
    ∃ j y, i<j ∧ j≤100 ∧ j≤y ∧ Path 2 i x j y := by
  have si := digit (by omega : i<100)
  have sx := digit (by omega : x<100)
  unfold sum at si sx
  have dx : x/10=q := by omega
  let v := x+D.s x+2-D.s i
  have e : v+D.s i=x+D.s x+2 := by unfold v;omega
  by_cases hit : i+1≤v
  · exact ⟨i+1,v,by omega,by omega,hit,.step e (.refl _ _)⟩
  have next : i<10*q+11 := by omega
  have top : v<10*q+10 := by omega
  obtain ⟨j,y,prog,lim,high,p⟩ := regain hq (i:=i+1) (by omega) top (by omega)
  exact ⟨j,y,by omega,lim,high,.step e p⟩
termination_by 10*q+11-i
decreasing_by omega

/-- A loss of the inequality x≥i requires exactly one tens carry
    with an initial gap of at most three. -/
private theorem forward {i x : Nat} (low : i≤x) (small : x<100) :
    ∃ j y, i<j ∧ j≤100 ∧ j≤y ∧ Path 2 i x j y := by
  have si := digit (by omega : i<100)
  have sx := digit small
  unfold sum at si sx
  let v := x+D.s x+2-D.s i
  have e : v+D.s i=x+D.s x+2 := by unfold v;omega
  by_cases hit : i+1≤v
  · exact ⟨i+1,v,by omega,by omega,hit,.step e (.refl _ _)⟩
  have carry : x/10=i/10+1 ∧ x≤i+3 := by omega
  obtain ⟨j,y,prog,lim,high,p⟩ := regain (q:=i/10) (i:=i+1) (x:=v)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨j,y,by omega,lim,high,.step e p⟩

private theorem hundred {i x : Nat} (time : i≤100) (low : i≤x) :
    ∃ j y, j≤100 ∧ 100≤y ∧ Path 2 i x j y := by
  by_cases top : 100≤x
  · exact ⟨i,x,time,top,.refl _ _⟩
  obtain ⟨t,v,prog,lim,high,p⟩ := forward low (by omega)
  obtain ⟨j,y,big,up,r⟩ := hundred lim high
  exact ⟨j,y,big,up,p.trans r⟩
termination_by 100-i
decreasing_by omega

/-- First reach the end of the current hundred. The remaining
    aligned interval is covered by the general lower comparison. -/
theorem checkpoint {i x E : Nat} (align : 100 ∣ E) (time : i≤E) (low : i≤x)
    (ph : allowed 2 i x=true) : ∃ j y, j≤E ∧ E≤y ∧ Path 2 i x j y := by
  by_cases done : E≤x
  · exact ⟨i,x,time,done,.refl _ _⟩
  let C := 100*(i/100)
  have div : 100 ∣ C := Nat.dvd_mul_right _ _
  have ci : C≤i := by unfold C;omega
  have room : C+100≤E := by omega
  obtain ⟨t,v,lim,up,p⟩ := hundred (by unfold C;omega : i-C≤100) (by omega : i-C≤x-C)
  have digits (a : Nat) (ha : a<100) : D.s (C+a)=D.s C+D.s a :=
    Speed.prefixDigits (n:=2) div ha
  obtain ⟨l,z,clock,hit,q⟩ := Speed.translate (by rfl : 2+D.s C=2+D.s C)
    digits digits p lim up
  rw [Nat.add_sub_of_le ci,Nat.add_sub_of_le (Nat.le_trans ci low)] at q
  have ready : Ready (C+100) l z := ⟨Nat.dvd_add div (Nat.dvd_refl _),hit,.inl clock⟩
  obtain ⟨j,y,final,top,r⟩ := fromReady (by decide) align (by omega) ready (q.phase ph)
  exact ⟨j,y,final,top,q.trans r⟩

end Classification.Decimal.Ascend
