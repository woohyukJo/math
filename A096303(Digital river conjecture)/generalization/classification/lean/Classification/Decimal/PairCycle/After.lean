import Classification.Decimal.PairCycle.Defs

namespace Classification.Decimal.PairCycle
open Ascend

variable {C c m x n t H v : Nat}

/-- Below ten the completed tens row in Ascend.cap is absent. -/
private def upper (v : Nat) := if v<10 then 2*v else Ascend.cap v

private theorem upperBound {r : Nat} (le : r≤v) (small : v<2000) :
    r+D.s r≤upper v := by
  unfold upper
  split
  · rw [D.small r (by change _<10;omega)]
    omega
  exact capBound le small

/-- H is a lower bound on the carry weight. Stop at a strictly
    negative deficit, and require all intermediate bounds to decrease. -/
private def clear (H : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,t,v =>
    let r := upper v+1+dig t
    decide (v<2000) && (decide (r<H) ||
      (decide (r-H≤v) && clear H n (t+1) (r-H)))

private theorem smallChecks :
    clear 18 5 0 36=true ∧ clear 27 10 0 90=true ∧
    clear 36 10 0 180=true ∧ clear 126 19 0 1839=true := by
  decide +kernel

private theorem next (bd : PairCycle.Boundary C m) (time : t<21)
    (neg : x<C) (room : C-1-x+12≤10^m) (c : Nat) :
    ∃ y, y+D.s (C+t)=x+D.s x+c ∧
      (y<C → C-1-y+9*m+c=C-1-x+D.s (C-1-x)+1+D.s t) := by
  obtain ⟨order,div,pos,drop⟩ := bd
  have below := leftDigits div pos (by omega : C-1-x<10^m)
  rw [show C-1-(C-1-x)=x by omega] at below
  have high : 100≤10^m := D.pow_mono order
  have above := Speed.prefixDigits div (by omega : t<10^m)
  have dx : D.s (C-1-x)≤9*m := D.lowDigits m _ (by change _<10^m;omega)
  have dt : D.s t≤10 := by rw [digit (by omega),sum];omega
  have := Nat.le_of_dvd pos div
  have enough : D.s (C+t)≤x+D.s x+c := by omega
  refine ⟨x+D.s x+c-D.s (C+t),by omega,?_⟩
  intro h
  omega

private def ReturnBy (C c x t n : Nat) :=
  ∃ j y, j≤t+n ∧ C≤y ∧ Path c (C+t) x (C+j) y

private theorem checkedReturn (bd : PairCycle.Boundary C m) (time : t+n≤21)
    (weight : H≤9*m) (size : v+12≤10^m) (low : C≤x+1+v)
    (test : clear H n t v=true) : ReturnBy C c x t n := by
  induction n generalizing x t v with
  | zero => rw [clear] at test;contradiction
  | succ n ih =>
    by_cases hit : C≤x
    · exact ⟨t,x,by omega,hit,.refl _ _⟩
    simp only [clear,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
    obtain ⟨y,step,nextDef⟩ := next bd (by omega : t<21) (by omega : x<C) (by omega) c
    by_cases enough : C≤y
    · exact ⟨t+1,y,by omega,enough,.step step (.refl _ _)⟩
    have eq := nextDef (by omega)
    have := upperBound (by omega : C-1-x≤v) test.1
    have := digEq t (by omega)
    obtain ⟨smaller,more⟩ := test.2.resolve_left (by omega)
    obtain ⟨j,z,lim,top,p⟩ := ih (x:=y) (by omega) (by omega) (by omega) more
    exact ⟨j,z,by omega,top,.step step p⟩

/-- At large orders the deficit decreases by at least 6m every step. -/
private theorem largeReturn (bd : PairCycle.Boundary C m) (big : 112≤m)
    (time : t+n≤21) (low : C≤x+n*(6*m)) : ReturnBy C c x t n := by
  induction n generalizing x t with
  | zero =>
    rw [Nat.zero_mul] at low
    by_cases high : C≤x
    · exact ⟨t,x,by omega,high,.refl _ _⟩
    omega
  | succ n ih =>
    by_cases high : C≤x
    · exact ⟨t,x,by omega,high,.refl _ _⟩
    have room : 300*m+600<10^m := Reverse.growth D _ (by omega)
    have bound := Nat.mul_le_mul_right (6*m) (by omega : n+1≤21)
    rw [Nat.succ_mul] at low bound
    obtain ⟨y,step,nextDef⟩ := next bd (by omega : t<21) (by omega : x<C) (by omega) c
    by_cases done : C≤y
    · exact ⟨t+1,y,by omega,done,.step step (.refl _ _)⟩
    have := nextDef (by omega)
    have := Speed.shortDigits (by omega : 64≤2*m) (by omega : C-1-x≤81*(2*m))
    have : D.s t≤10 := by rw [digit (by omega),sum];omega
    obtain ⟨j,z,lim,top,p⟩ := ih (x:=y) (t:=t+1) (by omega) (by omega)
    exact ⟨j,z,by omega,top,.step step p⟩

theorem after {C c m x : Nat} (bd : PairCycle.Boundary C m) (cap : Cap m<10^m)
    (low : C≤x+1+Cap m) (neg : x<C) :
    ∃ t y, t≤Limit m ∧ C≤y ∧ Path c C x (C+t) y := by
  have order := bd.1
  have enough : C-1-x≤Cap m ∧ C-1-x<10^m := by omega
  obtain ⟨two,three,four,more⟩ := smallChecks
  suffices endAt : ∃ n≤Limit m, ReturnBy C c x 0 n by
    obtain ⟨n,le,t,y,lim,high,p⟩ := endAt
    rw [Nat.add_zero] at p
    exact ⟨t,y,by omega,high,p⟩
  unfold Cap at enough
  unfold Limit
  by_cases m2 : m=2
  · subst m
    rw [if_pos rfl] at enough
    exact ⟨5,by decide,checkedReturn bd (by decide) (by decide) (by decide) (by omega) two⟩
  rw [if_neg m2] at enough
  by_cases m3 : m=3
  · subst m
    rw [if_pos rfl] at enough
    exact ⟨10,by decide,checkedReturn bd (by decide) (by decide) (by decide) (by omega) three⟩
  rw [if_neg m3] at enough
  by_cases m13 : m≤13
  · rw [if_pos m13] at enough ⊢
    have : 10000≤10^m := D.pow_mono (by omega : 4≤m)
    exact ⟨10,by decide,checkedReturn bd (by decide) (by omega) (by omega) (by omega) four⟩
  rw [if_neg m13] at enough ⊢
  by_cases m111 : m≤111
  · rw [if_pos m111] at enough
    have : 10000≤10^m := D.pow_mono (by omega : 4≤m)
    exact ⟨19,by decide,checkedReturn bd (by decide) (by omega) (by omega) (by omega) more⟩
  rw [if_neg m111] at enough
  exact ⟨21,by decide,largeReturn bd (by omega) (by decide) (by omega)⟩

end Classification.Decimal.PairCycle
