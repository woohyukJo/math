import Classification.Six.Rows.Late

namespace Classification.Six.Rows
open Clock

/-- On the last few clocks the complement of the clock and the
    position both have at most h/5 digits. -/
theorem tailTwo {h : Nat} {f : Nat → Nat} (s : Sort.Scale h f) :
    Tail h 2 2 (Sort.cut h) (6^h) (6*h) := by
  intro i j x y start time low tag p
  have hh := s.big
  obtain ⟨room,_,small,big,_⟩ := Sort.ample s
  have cap {t v : Nat} (ht : t≤6^h) (path : Track 2 0 i x t v) : v≤Sort.top h :=
    (Sort.bounded s (by decide) (.inr start) ht (by omega) tag path).1
  have high := cap time p
  refine ⟨by omega,?_⟩
  suffices bound : ∀ t v, t≤6^h → Track 2 0 i x t v → v≤6*h ∨ v+t≤6^h by
    have := bound j y time p;omega
  intro t v stop path
  induction path with
  | start => exact .inl low
  | @step t v z past le upd ih =>
    have := ih (by omega)
    by_cases early : t+1+Sort.top h≤6^h
    · have := cap stop (.step past le upd)
      omega
    have := cap (by omega) past
    have digit : R.s v≤5*(h/5) := R.lowDigits (h/5) v (by change _<6^(h/5);omega)
    have cost : R.s (6^h-1-t)+R.s t=5*h := R.complement h t stop
    have : R.s (6^h-1-t)≤5*(h/5) :=
      R.lowDigits (h/5) _ (by change _<6^(h/5);omega)
    omega

theorem firstEnd {h : Nat} {w : Int} {f : Nat → Nat} (s : Sort.Scale h f)
    (g : State h f 2 4 0 w) (low : w.toNat≤4*6^(h-1)+2*6^(h-8)+4) :
    ∃ z, State h f 1 3 0 z ∧ z.toNat≤6*h ∧
      R.Reaches (Sort.inner h) (point h 2 0 w) (point h 1 0 z) := by
  have hh := s.big
  have wide : 300*(h-1)+600<6^(h-1) := Reverse.growth R _ (by omega)
  have thin : 2*6^(h-8)<6^(h-1) := R.double (by omega : h-8<h-1)
  have scale : 6^h=6*6^(h-1) := by
    rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have ready : ∃ i x : Nat, i≤2 ∧ i+1≤x+2 ∧ x≤5*6^(h-1)+4 ∧
      State h f 2 4 i x ∧ Walk h 2 0 w i x := by
    by_cases tiny : w.toNat≤6*h
    · obtain ⟨i,x,time,a,b,st,p⟩ := start s g tiny
      exact ⟨i,x,time,by omega,by omega,st,p⟩
    refine ⟨0,w.toNat,by decide,by omega,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0≤w)]
    exact ⟨g,Walk.refl _ _ _ _⟩
  obtain ⟨i,x,time,ok,lim,st,p⟩ := ready
  have tag := st.tag.tagged (by unfold Label;decide : Label 4 1) (by omega)
  rw [Int.toNat_ofNat] at tag
  obtain ⟨j,y,b,top,q⟩ := Six.exit (by unfold Mode;decide) tag
    (Nat.pow_dvd_pow 6 (by omega : 2≤h)) (by omega) ok
  obtain ⟨t,v,_,lt,cap,path,state,walk⟩ := cross s st b top q
  have late : Sort.cut h≤t := by
    obtain ⟨room,_,_,_,small⟩ := Sort.ample s
    by_cases early : t<Sort.cut h
    · have := Nat.mul_le_mul_left (5*h+2) (show t+1-i≤Sort.cut h by omega)
      have := waitBelow (n:=h) (by omega) (fromPath path)
      omega
    omega
  have label : Label 3 2 := by unfold Label;decide
  obtain ⟨z,last,tail,small⟩ := continueActive s state label (tailTwo s)
    (Nat.le_refl _) late (by omega) (begin state label late (by omega))
  refine ⟨z,switch s last (by decide),small,?_⟩
  rw [← boundary (by decide : 0<2 ∧ 2≤4) h z]
  exact (p.trans walk).trans tail

end Classification.Six.Rows
