import Classification.Seven.After

namespace Classification.Seven.Fast

private def steady (V S : Nat) :=
  (List.range (V+1)).all fun x => decide (x+dig x≤V+7 ∧ dig x≤S)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1500000 in
private theorem checks : steady 19 7=true ∧ steady 37 10=true ∧ steady 67 12=true ∧
    steady 121 13=true ∧ steady 205 15=true ∧ steady 373 18=true ∧
    steady 709 19=true := by decide +kernel

private theorem stationary {m V S : Nat} (test : steady V S=true)
    (small : V<117649) (lo : 6*m≤V) (room : V<7^m)
    (budget : V+2*S<2*(6*m)+11) (sum : S<6*m+5) :
    ∃ V S, R.Rev (-7) (6*m) V false ∧ V<7^m ∧ (∀ x≤V, R.s x≤S) ∧
      V+2*S<2*(6*m)+11 ∧ S<6*m+5 := by
  have atMost (x : Nat) (hx : x≤V) : x+R.s x≤V+7 ∧ R.s x≤S := by
    rw [digEq x (by omega)]
    exact of_decide_eq_true (List.all_eq_true.mp test x (List.mem_range.mpr (Nat.lt_succ_of_le hx)))
  refine ⟨V,S,?_,room,fun x hx => (atMost x hx).2,budget,sum⟩
  intro c hc
  refine ⟨fun _ => V,fun i => ⟨lo,Nat.le_refl V,?_⟩⟩
  intro x hx _
  have := (atMost x hx).1
  change ((x+R.s x:Nat):Int)+c≤(V:Int)+R.s i
  omega

/-- The first intermediate pivot has leading digits 13 in base
    seven. Successive pivots have ratio at most 3/2. -/
private theorem roundUp {J p : Nat} (hp : 3≤p)
    (lo : 7^p≤J) (hi : J<7^(p+1)) :
    ∃ U, J≤U ∧ 2*U≤3*J ∧ U≤7^(p+1) ∧ R.s U≤6 := by
  have shift (q n : Nat) : R.s (q*7^n)=R.s q := by
    have h : R.s (q*7^n+0)=R.s q+R.s 0 := R.prefixSum q n 0 (R.pow_pos n)
    simpa only [Nat.add_zero,R.s_zero] using h
  have sub : 7^p=7*7^(p-1) := by
    rw [← Nat.pow_succ',show (p-1).succ=p by omega]
  rw [Nat.pow_succ] at hi ⊢
  by_cases a : J≤10*7^(p-1)
  · exact ⟨10*7^(p-1),a,by omega,by omega,by rw [shift,digEq _ (by decide)];decide⟩
  have one (q : Nat) (b : J≤q*7^p) (c : 2*(q*7^p)≤3*J) (d : q≤6) :
      ∃ U, J≤U ∧ 2*U≤3*J ∧ U≤7^p*7 ∧ R.s U≤6 := by
    have e := Nat.mul_le_mul_right (7^p) d
    exact ⟨q*7^p,b,c,by omega,by rw [shift,R.small q (by change q<7;omega)];omega⟩
  by_cases b : J≤2*7^p
  · exact one 2 b (by omega) (by decide)
  by_cases c : J≤3*7^p
  · exact one 3 c (by omega) (by decide)
  by_cases d : J≤4*7^p
  · exact one 4 d (by omega) (by decide)
  by_cases e : J≤5*7^p
  · exact one 5 e (by omega) (by decide)
  by_cases f : J≤6*7^p
  · exact one 6 f (by omega) (by decide)
  exact ⟨7^p*7,by omega,by omega,Nat.le_refl _,
    by rw [← Nat.pow_succ,show R.s (7^(p+1))=1 from R.powSum _];decide⟩

private theorem shortWord : R.Rev (-1) 49 85 false := by
  obtain ⟨f,g⟩ := ReverseWord.periodic (H:=49) (V:=85) (M:=0) (a:=0) (b:=1) (n:=3)
    (by decide) (by decide) (by decide +kernel)
  intro c hc
  refine ⟨f,fun i => ⟨(g i).1,(g i).2.1,?_⟩⟩
  intro x hx _
  have := (g i).2.2.2 x hx
  change ((x+R.s x:Nat):Int)+c≤(f i:Int)+R.s i
  omega

private theorem excess {m p : Nat} (hm : 100≤m) (lo : 7^p≤6*m) :
    ∃ W, R.Rev (-1) (6*(p+1)) W false ∧ 2*W+4*(6*(p+2))<6*m := by
  by_cases short : p≤7
  · exact ⟨85,R.revMono shortWord (by omega) (by omega) (by omega),by omega⟩
  have g := largeRev ReverseWord.zero ReverseWord.negative (by omega : 61≤p+53)
  have : 300*(p-1)+600<7^(p-1) := Reverse.growth R _ (by omega)
  have size : 7^p=7*7^(p-1) := by rw [← Nat.pow_succ',show (p-1).succ=p by omega]
  exact ⟨_,R.revMono g (by omega) (by omega) (Nat.le_refl _),by omega⟩

theorem control (m : Nat) (hm : 2≤m) :
    ∃ V S, R.Rev (-7) (6*m) V false ∧ V<7^m ∧ (∀ x≤V, R.s x≤S) ∧
      V+2*S<2*(6*m)+11 ∧ S<6*m+5 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := checks
  have two : 49≤7^m := R.pow_mono hm
  by_cases m3 : m≤3
  · exact stationary a (by decide) (by omega) (by omega) (by omega) (by omega)
  have four : 2401≤7^m := R.pow_mono (by omega : 4≤m)
  by_cases m6 : m≤6
  · exact stationary b (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases m11 : m≤11
  · exact stationary c (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases m20 : m≤20
  · exact stationary d (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases m34 : m≤34
  · exact stationary e (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases m62 : m≤62
  · exact stationary f (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases m99 : m≤99
  · exact stationary g (by decide) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨p,lo,hi⟩ := R.ilog (6*m) (by omega)
  change 7^p≤6*m at lo
  change 6*m<7^(p+1) at hi
  have hp : 3≤p := by
    by_cases h : 3≤p
    · exact h
    have : 7^(p+1)≤343 := R.pow_mono (by omega : p+1≤3)
    omega
  obtain ⟨U,left,round,top,digit⟩ := roundUp hp lo hi
  obtain ⟨W,rev,budget⟩ := excess (by omega : 100≤m) lo
  have grow : 300*m+600<7^m := Reverse.growth R _ (by omega)
  have len : U+W<7^(p+2) := by rw [Nat.pow_succ];omega
  refine ⟨U+W,6*(p+2),?_,by omega,fun x hx => R.lowDigits _ _ (Nat.lt_of_le_of_lt hx len),
    by omega,by omega⟩
  apply R.pivotRev (P:=U) (L:=6*(p+1)) (by omega)
  · intro x hx
    have : R.s x≤6*(p+1) := R.lowDigits (p+1) _ (Nat.lt_of_lt_of_le hx top)
    unfold ZeroCycle.Short.Radix.F
    omega
  exact R.revMono rev (by omega) (Nat.le_refl _) (Nat.le_refl _)

end Classification.Seven.Fast
