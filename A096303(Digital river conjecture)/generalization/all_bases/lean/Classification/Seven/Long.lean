import Classification.Seven.Defs

namespace Classification.Seven

/-- Beyond the last finite ceiling, one pivot at the next power of
    seven reduces the floor from 6m to 6(p+1). -/
theorem largeRev (zero : R.Rev 0 96 530 false) (negative : R.Rev (-1) 366 873 false)
    {m : Nat} (hm : 61≤m) : R.Rev (-1) (6*m) (49*m) false := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨p,lo,hi⟩ := R.ilog (6*m) (by omega)
    change 7^p≤6*m at lo
    change 6*m<7^(p+1) at hi
    have big : 3≤p := by
      by_cases ok : 3≤p
      · exact ok
      have : 7^(p+1)≤343 := R.pow_mono (by omega : p+1≤3)
      omega
    have extra : ∃ V, R.Rev 0 (6*(p+1)) V false ∧ 7^(p+1)+V≤49*m := by
      rw [Nat.pow_succ]
      by_cases first : p=3
      · subst p
        exact ⟨530,R.revMono zero (by decide) (by decide) (Nat.le_refl _),by omega⟩
      refine ⟨7^p,?_,by omega⟩
      by_cases short : p≤15
      · have : 2401≤7^p := R.pow_mono (by omega : 4≤p)
        exact R.revMono zero (by decide) (by omega) (by omega)
      by_cases mid : p<60
      · have base : R.Rev (-1) (6*(p+1)) (7^4) false :=
          R.revMono negative (by decide) (by omega) (by decide)
        have t : R.Rev 0 (6*(p+1)) (7^16) false :=
          R.boostFour (c:=0) (u:=4) (by decide) (by decide) base
        exact R.revMono t (by decide) (Nat.le_refl _) (R.pow_mono (by omega : 16≤p))
      have growth : 300*p+600<7^p := Reverse.growth R p (by omega)
      let u := p/4
      have : 300*u+600<7^u := Reverse.growth R u (by unfold u;omega)
      have base : R.Rev (-1) (6*(p+1)) (7^u) false :=
        R.revMono (ih (p+1) (by omega) (by omega)) (by decide) (Nat.le_refl _) (by unfold u at *;omega)
      have t : R.Rev 0 (6*(p+1)) (7^(4*u)) false :=
        R.boostFour (c:=0) (u:=u) (by unfold u;omega) (by decide) base
      exact R.revMono t (by decide) (Nat.le_refl _) (R.pow_mono (by unfold u;omega : 4*u≤p))
    obtain ⟨V,r,b⟩ := extra
    have g : R.Rev (-1) (6*m) (7^(p+1)+V) false :=
      R.powPivot (L:=6*(p+1)) (p+1) (by change 6*m≤7^(p+1)+_;omega)
        (by change ((6*(p+1):Nat):Int)+(-1)≤_;omega) r
    exact R.revMono g (by decide) (Nat.le_refl _) b

end Classification.Seven
