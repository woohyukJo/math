import Classification.OctalReverse

namespace Classification.Octal.Ascend

variable {C K c i x j n m V r lo hi : Nat}

theorem ceilingOfRev (N : Nat) (g : O.Rev (-1) K V false) :
    ∃ f, Ceiling K N V f := by
  obtain ⟨f,b⟩ := g (-1) (by decide)
  refine ⟨f,⟨fun t _ => (b t).2.1,fun t _ => ?_,?_⟩⟩
  · have := (b t).1;omega
  intro t _ y hy
  have := (b t).2.2 y hy (by intro;contradiction)
  unfold ZeroCycle.Short.Radix.F at this
  omega

theorem fallFromRev (hc : 1≤c)
    (align : 8^m ∣ C) (drop : O.s (C-1)+1=O.s C+7*m)
    (time : i+1+j=C) (small : j<8^m) (high : C≤x) (digitBound : O.s C≤O.s x)
    (lim : V<8^m) (rev : O.Rev (-1) (7*m) V false)
    (post : ∀ r≤V, Return C c 9 C (C-1-r)) : Return C c 9 i x := by
  have pos : 0<C := by omega
  have sz := Nat.le_of_dvd pos align
  obtain ⟨f,g⟩ := ceilingOfRev (8^m) rev
  exact fall hc (by omega) lim (fun _ h => leftDigits align pos h) g post drop time small high digitBound

theorem afterSound (hc : 1≤c) (order : 4≤m)
    (align : 8^m ∣ C) (pos : 0<C) (drop : O.s (C-1)+1=O.s C+7*m)
    (floor : lo≤7*m) (time : i+n≤9) (le : r≤V)
    (g : afterCheck lo n i V=true) :
    Return C c (i+n) (C+i) (C-1-r) := by
  have sz := Nat.le_of_dvd pos align
  have wide : 4096≤8^m := Nat.pow_le_pow_right (by decide : 0<8) order
  have bd := boundary (Nat.dvd_trans (Nat.pow_dvd_pow 8 (by omega : 2≤m)) align) pos drop
  induction n generalizing i V r with
  | zero => rw [afterCheck] at g;contradiction
  | succ n ih =>
    rw [afterCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,decide_eq_true_eq] at g
    have bound := capBound le g.1
    have e := leftDigits align pos (by omega : r<8^m)
    have z := bd.above i (by omega)
    rw [digEq i (by omega)] at z
    let y := C-1-r+O.s (C-1-r)+c-O.s (C+i)
    have eq : y+O.s (C+i)=C-1-r+O.s (C-1-r)+c := by
      have : O.s r≤28 := O.lowDigits 4 r (by change r<4096;omega)
      have digit : dig i≤8 := by unfold dig;omega
      unfold y;omega
    by_cases hit : C≤y
    · exact ⟨C+i+1,y,by omega,by omega,hit,.step eq (.refl _ _)⟩
    have rest := g.2.resolve_left (by omega)
    obtain ⟨k,v,prog,lim,ok,path⟩ := ih (i:=i+1) (r:=C-1-y) (by omega) (by omega) rest
    rw [show C-1-(C-1-y)=y by omega] at path
    exact ⟨k,v,by omega,by omega,ok,.step eq path⟩

theorem mediumFall (hc : 1≤c) (order : 4≤m) (size : m≤73)
    (align : 8^m ∣ C) (drop : O.s (C-1)+1=O.s C+7*m)
    (time : i+1+j=C) (small : j<8^m) (high : C≤x) (digitBound : O.s C≤O.s x) :
    Return C c 9 i x := by
  obtain ⟨g₁,g₂,g₃,g₄,_⟩ := groups
  have useGroup (lo hi V : Nat) (l : lo≤7*m) (u : 7*m≤hi) (f : hi≤V)
      (v : V<1024) (g : group lo hi V=true) : Return C c 9 i x := by
    rw [group,Bool.and_eq_true] at g
    have wide : 4096≤8^m := Nat.pow_le_pow_right (by decide : 0<8) order
    have win : O.Rev (-1) hi V false := cyclic v f g.1
    refine fallFromRev hc align drop time small high digitBound (V:=V) (by omega)
      (O.revMono win (by omega) u (Nat.le_refl _)) ?_
    exact fun _ le => afterSound hc order align (by omega) drop l (by decide) le g.2
  rcases (show m≤9 ∨ (10≤m ∧ m≤18) ∨ (19≤m ∧ m≤50) ∨ 51≤m by omega) with b|b|b|b
  · exact useGroup _ _ _ (by omega) (by omega) (by decide) (by decide) g₁
  · exact useGroup _ _ _ (by omega) (by omega) (by decide) (by decide) g₂
  · exact useGroup _ _ _ (by omega) (by omega) (by decide) (by decide) g₃
  exact useGroup _ _ _ (by omega) (by omega) (by decide) (by decide) g₄

end Classification.Octal.Ascend
