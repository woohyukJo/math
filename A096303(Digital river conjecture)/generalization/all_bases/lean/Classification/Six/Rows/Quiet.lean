import Classification.Six.Rows.Defs

namespace Classification.Six.Rows

theorem quietCut {t : Nat} (lo : 2*6^6+1≤t) (lt : t<6^7) : 3≤R.s t := by
  have split : R.s t=R.s (t/6^6)+R.s (t%6^6) := R.splitDigit t 6
  rw [R.small (t/6^6) (by change _<6;omega)] at split
  by_cases big : 3≤t/6^6
  · omega
  have := R.s_pos (t%6^6) (by omega)
  omega

/-- The remaining prefixes pay for the coefficient reduction. Once
    the remaining clock length falls below the peak allowance, each
    step decreases the position by at least one. -/
theorem quiet {h c a i j x y q : Nat} {f : Nat → Nat}
    (s : Sort.Scale h f) (kind : a=1 ∨ a=2) (hc : c≤4)
    (start : q*6^(h-7)≤i) (cheap : ∀ t, q≤t → t<6^7 → c≤a-1+R.s t)
    (time : j≤6^h) (low : x≤6*h) (tag : Tagged a c 0 i x)
    (p : Track c 0 i x j y) : y<6^h ∧ (j=6^h → y≤6*h) := by
  have hh := s.big
  obtain ⟨room,_,small,big,_⟩ := Sort.ample s
  have order := p.time
  by_cases last : i=6^h
  · rw [p.same (by omega)]
    have := Reverse.growth R h (by omega)
    change 300*h+600<6^h at this
    omega
  have limit : q<6^(h-(h-7)) := by
    by_cases le : 6^(h-(h-7))≤q
    · have w := Nat.mul_le_mul_right (6^(h-7)) le
      rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : h-7≤h)] at w
      omega
    omega
  have mode : Kind a (a-1) := by unfold Kind;omega
  have fit := heightFit (h/10)
  have tail : Block a c 0 (q*6^(h-7)) (6^h-q*6^(h-7)) 0
      (Sort.floor h) (Sort.top h) (Sort.floor h) := by
    apply suffix (by omega) (by omega) limit (by intro;omega) _
      (longFloor mode (by omega : 2≤h/10) (by omega : 2*height (h/10)+1≤h-7))
    intro t ht hi
    rw [show h-(h-7)=7 by omega] at hi
    rw [R.s_zero]
    have := cheap t ht hi
    omega
  have cap {t v : Nat} (ht : t≤6^h) (path : Track c 0 i x t v) : v≤Sort.top h :=
    by have := (tail start (by omega) (by omega) tag path).1;omega
  have high := cap time p
  refine ⟨by omega,?_⟩
  suffices bound : ∀ t v, t≤6^h → Track c 0 i x t v → v≤6*h ∨ v+t≤6^h by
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

end Classification.Six.Rows
