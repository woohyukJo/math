import Classification.Six.Highest

namespace Classification.Six.Fast

variable {h I i x : Nat}

private theorem atLast (hh : 22≤h) (eq : I+432=6^(h-1)) :
    R.s I+16=5*(h-1) ∧ R.s (I-1)+2=5*(h-1) := by
  have size : 1296≤6^(h-1) := R.pow_mono (by omega : 4≤h-1)
  have a : R.s (6^(h-1)-1-431)+R.s 431=5*(h-1) := R.complement _ _ (by change _<6^(h-1);omega)
  have b : R.s (6^(h-1)-1-432)+R.s 432=5*(h-1) := R.complement _ _ (by change _<6^(h-1);omega)
  rw [show 6^(h-1)-1-431=I by omega,show R.s 431=16 by rw [digEq _ (by decide)];decide] at a
  rw [show 6^(h-1)-1-432=I-1 by omega,show R.s 432=2 by rw [digEq _ (by decide)];decide] at b
  exact ⟨a,b⟩

theorem lastBoundary (hh : 22≤h) (eq : I+432=6^(h-1)) : Boundary I 3 := by
  have size : 1296≤6^(h-1) := R.pow_mono (by omega : 4≤h-1)
  have div : 216 ∣ 6^(h-1) := Nat.pow_dvd_pow 6 (by omega : 3≤h-1)
  have := atLast hh eq
  exact ⟨by decide,by change 216 ∣ I;omega,by omega,by omega⟩

/-- Below 6I the last ten positions are in the preceding suffix.
    Above it, the complement has at most four free digits and a
    leading digit at most one, so the digit sum stays at least that of I. -/
private theorem positionLow (hh : 22≤h) (eq : I+432=6^(h-1))
    (near : 6*I≤x+10) (small : x<6^h) :
    R.s I≤R.s x ∧ (x<6*I → R.s I+10≤R.s x) := by
  have bd := lastBoundary hh eq
  have atI := atLast hh eq
  have pow : 6^h=6*6^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  by_cases high : 6*I≤x
  · let r := 6^h-1-x
    have comp : R.s r+R.s x=5*h := R.complement h x small
    have d : R.s r=R.s (r/1296)+R.s (r%1296) := R.splitDigit r 4
    have upper : r/1296≤1 := by unfold r;omega
    rw [R.small (r/1296) (by change r/1296<6;omega)] at d
    have : R.s (r%1296)≤20 := R.lowDigits 4 _ (by change _<1296;omega)
    omega
  have div : 6^3 ∣ 6*I := Nat.dvd_mul_left_of_dvd bd.align 6
  let r := 6*I-1-x
  have rlim : r≤9 := by unfold r;omega
  have d := leftDigits div (by omega) (by omega : r<6^3)
  rw [show 6*I-1-r=x by unfold r;omega] at d
  have comp : R.s (6^h-1-2592)+R.s 2592=5*h :=
    R.complement h 2592 (by change 2592<6^h;omega)
  rw [show 6^h-1-2592=6*I-1 by omega,
    show R.s 2592=2 by rw [digEq _ (by decide)];decide] at comp
  have := R.s_self r
  omega

theorem hold (hh : 22≤h) (eq : I+432=6^(h-1))
    (near : I≤i+216) (time : i≤I+2) (top : 6*I≤x)
    (bound : ∀ j y, Path 4 i x j y → j≤I+2 → y<6^h) :
    ∃ y, 6*I≤y ∧ Path 4 i x (I+2) y := by
  have bd := lastBoundary hh eq
  have cost (t : Nat) (lo : I≤t+216) (hi : t<I+2) :
      R.s t≤R.s I+14 ∧ (I≤t → R.s t≤R.s I+1) := by
    by_cases before : t<I
    · have left := leftDigits bd.align bd.pos (by omega : I-1-t<6^3)
      rw [show I-1-(I-1-t)=t by omega] at left
      have := bd.drop;omega
    have right := rightDigits bd.align (by omega : t-I<6^3)
    rw [Nat.add_sub_of_le (by omega : I≤t),R.small (t-I) (by change _<6;omega)] at right
    omega
  suffices go : ∀ n t z, t+n=I+2 → Path 4 i x t z →
      6*I≤z+10 → (I<t → 6*I≤z) → ∃ y, 6*I≤y ∧ Path 4 t z (I+2) y from
    go (I+2-i) i x (by omega) (.refl _ _) (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro t z e _ _ high
    rw [Nat.add_zero] at e
    subst t
    exact ⟨z,high (by omega),.refl _ _⟩
  | succ n ih =>
    intro t z e p close _
    have := p.order
    have := cost t (by omega) (by omega)
    have := positionLow hh eq close (bound t z p (by omega))
    let v := z+R.s z+4-R.s t
    have size : 1296≤6^(h-1) := R.pow_mono (by omega : 4≤h-1)
    have step : v+R.s t=z+R.s z+4 := by unfold v;omega
    obtain ⟨y,up,q⟩ := ih (t+1) v (by omega) (p.trans (.step step (.refl _ _)))
      (by omega) (by omega)
    exact ⟨y,up,.step step q⟩

end Classification.Six.Fast
