import Classification.OctalNoMiddle

namespace Classification.Octal.Ascend

/-- Rounding the carry weight up to one of six sparse pivots
    costs at most half the weight itself. -/
private theorem fastPivot {K p : Nat} (hp : 3≤p)
    (lo : 8^p≤K) (hi : K<8^(p+1)) :
    ∃ U, K≤U ∧ 2*U≤3*K ∧ U≤8^(p+1) ∧ O.s U≤7 := by
  have shift (q n : Nat) : O.s (q*8^n)=O.s q := by
    have h : O.s (q*8^n+0)=O.s q+O.s 0 := O.prefixSum q n 0 (O.pow_pos _)
    simpa only [Nat.add_zero,O.s_zero] using h
  have sub : 8^p=8*8^(p-1) := by
    rw [← Nat.pow_succ',show (p-1).succ=p by omega]
  rw [Nat.pow_succ] at hi ⊢
  by_cases a : K≤12*8^(p-1)
  · have d : O.s 12=5 := by
      have e : O.s (8*1+4)=O.s 1+4 := O.digit 1 4 (by decide)
      rw [O.small 1 (by decide)] at e
      exact e
    exact ⟨12*8^(p-1),a,by omega,by omega,by rw [shift,d];decide⟩
  have one (q : Nat) (b : K≤q*8^p) (c : 2*(q*8^p)≤3*K) (d : q<8) :
      ∃ U, K≤U ∧ 2*U≤3*K ∧ U≤8^p*8 ∧ O.s U≤7 := by
    have e := Nat.mul_le_mul_right (8^p) (Nat.le_of_lt d)
    exact ⟨q*8^p,b,c,by omega,by rw [shift,O.small q d];omega⟩
  by_cases b : K≤2*8^p
  · exact one 2 b (by omega) (by decide)
  by_cases c : K≤3*8^p
  · exact one 3 c (by omega) (by decide)
  by_cases d : K≤4*8^p
  · exact one 4 d (by omega) (by decide)
  by_cases e : K≤6*8^p
  · exact one 6 e (by omega) (by decide)
  exact ⟨8^p*8,by omega,by omega,Nat.le_refl _,
    by rw [← Nat.pow_succ,show O.s (8^(p+1))=1 from O.powSum _];decide⟩

private theorem fastExcess {m p : Nat} (hm : 74≤m) (hp : 3≤p) (lo : 8^p≤7*m) :
    ∃ W, O.Rev 0 (7*(p+1)) W false ∧ 2*W+4*(7*(p+1)+1)+2<7*m := by
  by_cases small : p≤8
  · refine ⟨162,O.revMono lowBase (by omega) (by omega) (Nat.le_refl _),?_⟩
    by_cases low : p=3
    · omega
    have : 4096≤8^p := O.pow_mono (by omega : 4≤p)
    omega
  refine ⟨_,zeroBound (p+1) (by omega),?_⟩
  have grow : 300*(p-1)+600<8^(p-1) := Reverse.growth O _ (by omega)
  rw [show p+1-2=p-1 by omega]
  have e : 8^p=8*8^(p-1) := by rw [← Nat.pow_succ',show (p-1).succ=p by omega]
  omega

/-- The reverse ceiling for all large carries leaves enough room for
    two steps even if the digit sum is maximal on both inputs. -/
theorem fastCeiling (m p : Nat) (hm : 74≤m) (lo : 8^p≤7*m) (hi : 7*m<8^(p+1)) :
    ∃ V, O.Rev (-7) (7*m) V false ∧ V<8^m ∧ V<2*8^(p+1) ∧
      V+2*(7*(p+1)+1)+1<2*(7*m) := by
  have hp : 3≤p := by
    by_cases ok : 3≤p
    · exact ok
    have : 8^(p+1)≤512 := O.pow_mono (by omega : p+1≤3)
    omega
  obtain ⟨U,left,round,top,dig⟩ := fastPivot hp lo hi
  obtain ⟨W,rev,budget⟩ := fastExcess hm hp lo
  have grow : 300*m+600<8^m := Reverse.growth O m (by omega)
  refine ⟨U+W,?_,by omega,by omega,by omega⟩
  apply O.pivotRev (P:=U) (L:=7*(p+1)) (by omega)
  · intro x hx
    have : O.s x≤7*(p+1) := O.lowDigits (p+1) _ (Nat.lt_of_lt_of_le hx top)
    unfold ZeroCycle.Short.Radix.F
    omega
  exact O.revMono rev (by omega) (Nat.le_refl _) (Nat.le_refl _)

/-- Package the height and digit-sum ceilings without a chosen logarithm. -/
theorem fastControl (m : Nat) (hm : 74≤m) :
    ∃ V S, O.Rev (-7) (7*m) V false ∧ V<8^m ∧ (∀ x≤V, O.s x≤S) ∧
      V+2*S+1<2*(7*m) := by
  obtain ⟨p,lo,hi⟩ := O.ilog (7*m) (by omega)
  obtain ⟨V,rev,room,digit,fit⟩ := fastCeiling m p hm lo hi
  exact ⟨V,_,rev,room,fun _ h => shortSum (Nat.lt_of_le_of_lt h digit),fit⟩

end Classification.Octal.Ascend
