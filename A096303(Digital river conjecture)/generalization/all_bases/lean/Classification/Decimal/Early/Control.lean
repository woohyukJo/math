import Classification.Decimal.Front.Dip

namespace Classification.Decimal.Early
open Ascend

private def stationary (V S : Nat) :=
  (List.range (V+1)).all fun x => decide (x+dig x≤V+12 ∧ dig x≤S)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem shortChecks :
    stationary 32 11=true ∧ stationary 62 14=true ∧ stationary 108 18=true ∧
    stationary 214 19=true ∧ stationary 408 21=true ∧ stationary 714 24=true ∧
    stationary 1344 27=true := by decide +kernel

private theorem constantCeiling {m V S : Nat} (test : stationary V S=true)
    (small : V<100000) (lo : 9*m≤V) (room : V<10^m)
    (budget : V+2*S+1<2*(9*m+10)) :
    ∃ V S, D.Rev (-12) (9*m) V false ∧ V<10^m ∧ (∀ x≤V, D.s x≤S) ∧
      V+2*S+1<2*(9*m+10) := by
  have atMost (x : Nat) (hx : x≤V) : x+D.s x≤V+12 ∧ D.s x≤S := by
    rw [digEq x (by omega)]
    exact of_decide_eq_true (List.all_eq_true.mp test x (List.mem_range.mpr (Nat.lt_succ_of_le hx)))
  refine ⟨V,S,?_,room,fun x hx => (atMost x hx).2,budget⟩
  intro c hc
  refine ⟨fun _ => V,fun i => ⟨lo,Nat.le_refl V,?_⟩⟩
  intro x hx _
  have := (atMost x hx).1
  change ((x+D.s x:Nat):Int)+c≤(V:Int)+D.s i
  omega

/-- Round upwards to 1.5, 2, 3, 4, 6, 9 or 10 times the leading power.
    Adjacent ratios are at most 3/2, and the digit sums are at most 9. -/
private theorem pivot {K p : Nat} (hp : 3≤p)
    (lo : 10^p≤K) (hi : K<10^(p+1)) :
    ∃ U, K≤U ∧ 2*U≤3*K ∧ U≤10^(p+1) ∧ D.s U≤9 := by
  have shift (q n : Nat) : D.s (q*10^n)=D.s q := by
    have h : D.s (q*10^n+0)=D.s q+D.s 0 := D.prefixSum q n 0 (D.pow_pos n)
    simpa only [Nat.add_zero,D.s_zero] using h
  have sub : 10^p=10*10^(p-1) := by
    rw [← Nat.pow_succ',show (p-1).succ=p by omega]
  rw [Nat.pow_succ] at hi ⊢
  by_cases a : K≤15*10^(p-1)
  · exact ⟨15*10^(p-1),a,by omega,by omega,by rw [shift,digEq _ (by decide)];decide⟩
  have one (q : Nat) (b : K≤q*10^p) (c : 2*(q*10^p)≤3*K) (d : q<10) :
      ∃ U, K≤U ∧ 2*U≤3*K ∧ U≤10^p*10 ∧ D.s U≤9 := by
    have e := Nat.mul_le_mul_right (10^p) (Nat.le_of_lt d)
    exact ⟨q*10^p,b,c,by omega,by rw [shift,D.small q d];omega⟩
  by_cases b : K≤2*10^p
  · exact one 2 b (by omega) (by decide)
  by_cases c : K≤3*10^p
  · exact one 3 c (by omega) (by decide)
  by_cases d : K≤4*10^p
  · exact one 4 d (by omega) (by decide)
  by_cases e : K≤6*10^p
  · exact one 6 e (by omega) (by decide)
  by_cases f : K≤9*10^p
  · exact one 9 f (by omega) (by decide)
  exact ⟨10^p*10,by omega,by omega,Nat.le_refl _,
    by rw [← Nat.pow_succ,show D.s (10^(p+1))=1 from D.powSum _];decide⟩

/-- The remaining coefficient is at most -3, so the existing
    coefficient -2 estimate suffices even at unbounded lengths. -/
private theorem excess {m p : Nat} (hp : 3≤p) (lo : 10^p≤9*m) :
    ∃ W, D.Rev (-2) (9*(p+1)) W false ∧ 2*W+4*(9*(p+1)+1)+2<9*m := by
  by_cases small : p≤10
  · have : 1000≤10^p := D.pow_mono hp
    exact ⟨224,D.revMono medium (by omega) (by omega) (Nat.le_refl _),by omega⟩
  have grow : 300*p+600<10^p := Reverse.growth D p (by omega)
  by_cases mid : p≤110
  · exact ⟨1287,D.revMono upper (by omega) (by omega) (Nat.le_refl _),by omega⟩
  obtain ⟨_,W,rev,_,budget⟩ := longCeiling (9*(p+1)) (by omega)
  exact ⟨W,rev,by omega⟩

theorem control (m : Nat) (hm : 2≤m) :
    ∃ V S, D.Rev (-12) (9*m) V false ∧ V<10^m ∧ (∀ x≤V, D.s x≤S) ∧
      V+2*S+1<2*(9*m+10) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := shortChecks
  have two : 100≤10^m := D.pow_mono hm
  by_cases m3 : m≤3
  · exact constantCeiling a (by decide) (by omega) (by omega) (by omega)
  have four : 10000≤10^m := D.pow_mono (by omega : 4≤m)
  by_cases m6 : m≤6
  · exact constantCeiling b (by decide) (by omega) (by omega) (by omega)
  by_cases m12 : m≤12
  · exact constantCeiling c (by decide) (by omega) (by omega) (by omega)
  by_cases m23 : m≤23
  · exact constantCeiling d (by decide) (by omega) (by omega) (by omega)
  by_cases m45 : m≤45
  · exact constantCeiling e (by decide) (by omega) (by omega) (by omega)
  by_cases m79 : m≤79
  · exact constantCeiling f (by decide) (by omega) (by omega) (by omega)
  by_cases m149 : m≤149
  · exact constantCeiling g (by decide) (by omega) (by omega) (by omega)
  obtain ⟨p,lo,hi⟩ := D.ilog (9*m) (by omega)
  change 10^p≤9*m at lo
  change 9*m<10^(p+1) at hi
  have hp : 3≤p := by
    by_cases h : 3≤p
    · exact h
    have : 10^(p+1)≤1000 := D.pow_mono (by omega : p+1≤3)
    omega
  obtain ⟨U,left,round,top,digit⟩ := pivot hp lo hi
  obtain ⟨W,rev,budget⟩ := excess hp lo
  have grow : 300*m+600<10^m := Reverse.growth D m (by omega)
  refine ⟨U+W,9*(p+1)+1,?_,by omega,fun x hx => shortSum (by omega),by omega⟩
  apply D.pivotRev (P:=U) (L:=9*(p+1)) (by omega)
  · intro x hx
    have : D.s x≤9*(p+1) := D.lowDigits (p+1) _ (Nat.lt_of_lt_of_le hx top)
    unfold ZeroCycle.Short.Radix.F
    omega
  exact D.revMono rev (by omega) (Nat.le_refl _) (Nat.le_refl _)

end Classification.Decimal.Early
