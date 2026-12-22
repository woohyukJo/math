import Classification.Third.Gap

namespace Classification.Octal.Third
open Ascend Envelope

variable {n m : Nat}

/-- The last eighth of the first eighth supplies a gap of half
    its length. That delays entry into the next position word. -/
theorem raise (hm : 19≤m) (old : Slow m (7*m)) :
    Slow (m+2) (7*(m+2)+26) := by
  intro i x y low tag path avoid
  have a : 8^(m+1)=8*8^m := Nat.pow_succ'
  have b : 8^(m+2)=8*8^(m+1) := Nat.pow_succ'
  have big : 300*m+600<8^m := Reverse.growth O _ (by omega)
  obtain ⟨p,hp,size,room,shorter,fit,_⟩ := length hm
  have tiny : 8^p≤8^m := O.pow_mono (by omega : p≤m)
  have last {t v : Nat} (time : 8^(m+1)≤t) (gap : 2*v+8^m≤2*8^(m+1))
      (lab : Tagged 1 1 0 t v) (q : Path 1 t v (8^(m+2)) y) : 2*y≤8^(m+2) := by
    have g := close (r:=0) (b:=0) hm hp size room shorter (by decide) (by decide)
      (by decide : 1≤4) (by decide) (by rw [Nat.zero_mul,Nat.zero_add];exact time)
      (by simpa using gap) lab (by rw [Nat.one_mul];exact q : Path 1 t v ((0+1)*8^(m+2)) y)
    omega
  by_cases late : 8^(m+1)≤i
  · exact last late (by omega) tag path
  obtain ⟨v,l,t⟩ := Timing.cutPath path (by omega : i≤8^(m+1)) (by omega)
  have e : 8^(m+1)=7*8^m+8^m := by omega
  have g := l
  rw [e] at g
  have before := offset (B:=7*8^m) (by omega : 2≤m) (by decide : 7≤7) rfl
    (by intro;omega : 7*8^m<i → x≤7*8^m+7*m) (Nat.le_refl _) old tag (restrict avoid (by omega)) g
  exact last (Nat.le_refl _) (by omega) ((fromPath l).tagged tag) t

theorem lag (hn : 5≤n) : Slow n (7*n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i x y small
    by_cases base : n≤20
    · exact flat hn i x y (by omega)
    have h := raise (by omega : 19≤n-2) (ih (n-2) (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega : 2≤n)] at h
    exact h i x y (by omega)

theorem large (hn : 21≤n) : Slow n (7*n+26) := by
  have h := raise (by omega : 19≤n-2) (lag (by omega))
  rw [Nat.sub_add_cancel (by omega : 2≤n)] at h
  exact h

end Classification.Octal.Third
