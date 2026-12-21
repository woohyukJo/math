import Classification.Six.Defs

namespace Classification.Six

/-- The first power above 5m and its lower neighbour give a choice
    of pivot with digit sum at most two and controlled overshoot. -/
private theorem pivot {m p : Nat} (lo : 6^p≤5*m) (hi : 5*m<6^(p+1)) :
    ∃ U, 5*m≤U ∧ U≤15*m ∧ U≤6^(p+1) ∧ R.s U≤2 ∧ (5*m≤2*6^p → U=2*6^p) := by
  by_cases small : 5*m≤2*6^p
  · have digits : R.s (2*6^p+0)=R.s 2+R.s 0 := R.prefixSum 2 p 0 (R.pow_pos _)
    rw [Nat.add_zero,R.s_zero,Nat.add_zero,R.small 2 (by decide)] at digits
    exact ⟨2*6^p,small,by omega,by rw [Nat.pow_succ];omega,by omega,fun _ => rfl⟩
  have lim : 6^(p+1)≤15*m := by rw [Nat.pow_succ];omega
  exact ⟨_,Nat.le_of_lt hi,lim,Nat.le_refl _,by rw [show R.s (6^(p+1))=1 from R.powSum _];decide,by omega⟩

/-- One coefficient raise at length four suffices for all the
    intermediate floors, by placing a pivot at 6^4. -/
private theorem bridge (wide : R.Rev 1 216 1124 false) {p : Nat}
    (hp : 43≤p) (small : p≤111) :
    R.Rev 1 (5*(p+1)) (2*6^p) false := by
  have base : R.Rev 1 216 (6^4) false :=
    R.revMono wide (by decide) (by decide) (by decide)
  have raised : R.Rev 2 216 (6^16) false :=
    R.boostFour (c:=2) (u:=4) (by decide) (by decide) base
  have g : R.Rev 1 (5*(p+1)) (6^4+6^16) false :=
    R.powPivot (C:=1) (L:=216) 4 (by change 5*(p+1)≤6^4+216;omega) (by decide) raised
  have : 6^16≤6^p := R.pow_mono (by omega : 16≤p)
  exact R.revMono g (by omega) (Nat.le_refl _) (by omega)

/-- For large p, apply the shorter comparison at p+1 and raise its
    coefficient twice. Its initial length is floor(p/16). -/
private theorem doubleRaise {p : Nat} (hp : 112≤p)
    (prev : R.Rev (-1) (5*(p+1)) (25*(p+1)) false) :
    R.Rev 1 (5*(p+1)) (2*6^p) false := by
  let u := p/16
  have size : 7≤u ∧ 4*(4*u)≤p ∧ p<16*(u+1) := by unfold u;omega
  have top : 25*(p+1)≤6^u := by
    have g : 300*(u-1)+600<6^(u-1) := Reverse.growth R _ (by omega)
    have e : 6^u=6*6^(u-1) := by rw [← Nat.pow_succ',show (u-1).succ=u by omega]
    omega
  have start : R.Rev (-1) (5*(p+1)) (6^u) false :=
    R.revMono prev (by omega) (Nat.le_refl _) top
  have a : R.Rev 0 (5*(p+1)) (6^(4*u)) false :=
    R.boostFour (c:=0) (u:=u) (by omega) (by decide) start
  have b : R.Rev 1 (5*(p+1)) (6^(4*(4*u))) false :=
    R.boostFour (c:=1) (u:=4*u) (by omega) (by decide) a
  have : 6^(4*(4*u))≤6^p := R.pow_mono size.2.1
  exact R.revMono b (by omega) (Nat.le_refl _) (by omega)

theorem largeRev (one : R.Rev 1 40 593 false) (wide : R.Rev 1 216 1124 false)
    {m : Nat} (hm : 44≤m) : R.Rev (-1) (5*m) (25*m) false := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨p,lo,hi⟩ := R.ilog (5*m) (by omega)
    change 6^p≤5*m at lo
    change 5*m<6^(p+1) at hi
    have hp : 3≤p := by
      by_cases ok : 3≤p
      · exact ok
      have : 6^(p+1)≤216 := R.pow_mono (by omega : p+1≤3)
      omega
    obtain ⟨U,left,round,top,digit,near⟩ := pivot lo hi
    have extra : ∃ V, R.Rev 1 (5*(p+1)) V false ∧ U+V≤25*m := by
      by_cases first : p=3
      · subst p
        refine ⟨593,R.revMono one (by omega) (by omega) (Nat.le_refl _),?_⟩
        omega
      refine ⟨2*6^p,?_,by omega⟩
      by_cases small : p≤42
      · have : 1296≤6^p := R.pow_mono (by omega : 4≤p)
        exact R.revMono wide (by omega) (by omega) (by omega)
      by_cases mid : p≤111
      · exact bridge wide (by omega) mid
      have : 300*p+600<6^p := Reverse.growth R _ (by omega)
      exact doubleRaise (by omega) (ih (p+1) (by omega) (by omega))
    obtain ⟨V,rev,fit⟩ := extra
    have localBound : R.Rev (-1) (5*m) (U+V) false := by
      apply R.pivotRev (P:=U) (L:=5*(p+1)) (by omega)
      · intro x hx
        have : R.s x≤5*(p+1) := R.lowDigits _ _ (Nat.lt_of_lt_of_le hx top)
        unfold ZeroCycle.Short.Radix.F;omega
      exact R.revMono rev (by omega) (Nat.le_refl _) (Nat.le_refl _)
    exact R.revMono localBound (by omega) (Nat.le_refl _) fit

end Classification.Six
