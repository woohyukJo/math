import Classification.Six.After

namespace Classification.Six.Fast

private def steady (V S : Nat) :=
  (List.range (V+1)).all fun x => decide (x+dig x≤V+9 ∧ dig x≤S)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1500000 in
private theorem checks : steady 20 7=true ∧ steady 54 10=true ∧ steady 120 12=true ∧
    steady 244 15=true ∧ steady 489 16=true := by decide +kernel

private theorem stationary {m V S : Nat} (test : steady V S=true)
    (small : V<46656) (lo : 5*m-6≤V) (room : V<6^(m+1))
    (budget : V+2*S<2*(5*m)+15) :
    ∃ V S, R.Rev (-9) (5*m-6) V false ∧ V<6^(m+1) ∧ (∀ x≤V, R.s x≤S) ∧
      V+2*S<2*(5*m)+15 := by
  have atMost (x : Nat) (hx : x≤V) : x+R.s x≤V+9 ∧ R.s x≤S := by
    rw [digEq x (by omega)]
    exact of_decide_eq_true (List.all_eq_true.mp test x (List.mem_range.mpr (Nat.lt_succ_of_le hx)))
  refine ⟨V,S,?_,room,fun x hx => (atMost x hx).2,budget⟩
  intro c hc
  refine ⟨fun _ => V,fun i => ⟨lo,Nat.le_refl V,?_⟩⟩
  intro x hx _
  have := (atMost x hx).1
  change ((x+R.s x:Nat):Int)+c≤(V:Int)+R.s i
  omega

/-- Among half-power multiples it suffices to use the factors
    3/2, 2, 3, 4, 6. Successive ratios are at most 3/2. -/
private theorem roundUp {J p : Nat} (hp : 3≤p)
    (lo : 6^p≤J) (hi : J<6^(p+1)) :
    ∃ U, J≤U ∧ 2*U≤3*J ∧ U≤6^(p+1) ∧ R.s U≤4 := by
  have shift (q n : Nat) : R.s (q*6^n)=R.s q := by
    have h : R.s (q*6^n+0)=R.s q+R.s 0 := R.prefixSum q n 0 (R.pow_pos n)
    simpa only [Nat.add_zero,R.s_zero] using h
  have sub : 6^p=6*6^(p-1) := by
    rw [← Nat.pow_succ',show (p-1).succ=p by omega]
  rw [Nat.pow_succ] at hi ⊢
  by_cases a : J≤9*6^(p-1)
  · exact ⟨9*6^(p-1),a,by omega,by omega,by rw [shift,digEq _ (by decide)];decide⟩
  have one (q : Nat) (b : J≤q*6^p) (c : 2*(q*6^p)≤3*J) (d : q≤4) :
      ∃ U, J≤U ∧ 2*U≤3*J ∧ U≤6^p*6 ∧ R.s U≤4 := by
    have e := Nat.mul_le_mul_right (6^p) d
    exact ⟨q*6^p,b,c,by omega,by rw [shift,R.small q (by change q<6;omega)];omega⟩
  by_cases b : J≤2*6^p
  · exact one 2 b (by omega) (by decide)
  by_cases c : J≤3*6^p
  · exact one 3 c (by omega) (by decide)
  by_cases d : J≤4*6^p
  · exact one 4 d (by omega) (by decide)
  exact ⟨6^p*6,by omega,by omega,Nat.le_refl _,
    by rw [← Nat.pow_succ,show R.s (6^(p+1))=1 from R.powSum _];decide⟩

private theorem shortWord : R.Rev (-1) 36 63 false := by
  obtain ⟨f,g⟩ := ReverseWord.periodic (H:=36) (V:=63) (M:=0) (a:=0) (b:=1) (n:=2)
    (by decide) (by decide) (by decide +kernel)
  intro c hc
  refine ⟨f,fun i => ⟨(g i).1,(g i).2.1,?_⟩⟩
  intro x hx _
  have := (g i).2.2.2 x hx
  change ((x+R.s x:Nat):Int)+c≤(f i:Int)+R.s i
  omega

private theorem excess {m p : Nat} (hm : 100≤m) (lo : 6^p≤5*m) :
    ∃ W, R.Rev (-1) (5*(p+1)) W false ∧ 2*W+4*(5*(p+2))<5*m := by
  by_cases short : p≤6
  · exact ⟨63,R.revMono shortWord (by omega) (by omega) (by omega),by omega⟩
  have g := largeRev ReverseWord.revOne ReverseWord.revWide (by omega : 44≤p+37)
  have : 300*p+600<6^p := Reverse.growth R p (by omega)
  exact ⟨_,R.revMono g (by omega) (by omega) (Nat.le_refl _),by omega⟩

theorem control (m : Nat) (hm : 2≤m) :
    ∃ V S, R.Rev (-9) (5*m-6) V false ∧ V<6^(m+1) ∧ (∀ x≤V, R.s x≤S) ∧
      V+2*S<2*(5*m)+15 := by
  obtain ⟨a,b,c,d,e⟩ := checks
  have three : 216≤6^(m+1) := R.pow_mono (by omega : 3≤m+1)
  by_cases m5 : m≤5
  · exact stationary a (by decide) (by omega) (by omega) (by omega)
  have four : 1296≤6^(m+1) := R.pow_mono (by omega : 4≤m+1)
  by_cases m12 : m≤12
  · exact stationary b (by decide) (by omega) (by omega) (by omega)
  by_cases m25 : m≤25
  · exact stationary c (by decide) (by omega) (by omega) (by omega)
  by_cases m50 : m≤50
  · exact stationary d (by decide) (by omega) (by omega) (by omega)
  by_cases m99 : m≤99
  · exact stationary e (by decide) (by omega) (by omega) (by omega)
  obtain ⟨p,lo,hi⟩ := R.ilog (5*m) (by omega)
  change 6^p≤5*m at lo
  change 5*m<6^(p+1) at hi
  have hp : 3≤p := by
    by_cases h : 3≤p
    · exact h
    have : 6^(p+1)≤216 := R.pow_mono (by omega : p+1≤3)
    omega
  obtain ⟨U,left,round,top,digit⟩ := roundUp hp lo hi
  obtain ⟨W,rev,budget⟩ := excess (by omega : 100≤m) lo
  have grow : 300*(m+1)+600<6^(m+1) := Reverse.growth R _ (by omega)
  have len : U+W<6^(p+2) := by rw [Nat.pow_succ];omega
  refine ⟨U+W,5*(p+2),?_,by omega,fun x hx => R.lowDigits _ _ (Nat.lt_of_le_of_lt hx len),by omega⟩
  apply R.pivotRev (P:=U) (L:=5*(p+1)) (by omega)
  · intro x hx
    have : R.s x≤5*(p+1) := R.lowDigits (p+1) _ (Nat.lt_of_lt_of_le hx top)
    unfold ZeroCycle.Short.Radix.F
    omega
  exact R.revMono rev (by omega) (Nat.le_refl _) (Nat.le_refl _)

end Classification.Six.Fast
