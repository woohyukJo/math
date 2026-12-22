import Classification.Six.Half.Pair
import Classification.Six.Half.Twelve

namespace Classification.Six.Half

variable {n i x : Nat}

theorem stepC (hn : 2≤n) (a : A (6^n)) (b : B (6^n)) (prev : C (6^n)) :
    C (6^(n+1)) := by
  intro i x time low tag
  have sz : 36≤6^n := R.pow_mono hn
  rw [Nat.pow_succ'] at low ⊢
  have s := launch (q:=24) (l:=2) hn time (by omega) tag (by decide) (by decide) (by decide)
  have h : Hit 2 i x (2*6^n+2) (36*6^n) := s.loosen (by omega) (by omega)
  have p := h.enter hn (by decide : test 0 2 2 36=true) (by omega) (by decide : 36≤36)
  rw [Nat.sub_self,Nat.zero_mul] at p
  have first := finish (l:=4) hn tag p (by decide : balanced 2 1 2 36=true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have e : Hit 2 i x (6*6^n) (40*6^n) := first.loosen (by omega) (by omega)
  have input := e.enter hn (by decide : test 0 2 6 40=true) (by omega) (by decide : 36≤40)
  have next := input.move hn tag (by decide : balanced 2 2 6 36=true)
    (by decide : clean 6 6=true) (by decide : clean 36 12=true)
    (Nat.le_refl _) (Nat.le_refl _) (fun t v m => prev (by omega) v m)
  have second : Hit 2 i x (12*6^n) (48*6^n) := next.loosen (by omega) (by omega)
  obtain ⟨j,v,early,_,path⟩ :=
    second.enter hn (by decide : test 1 2 12 48=true) (by omega) (by decide : 48≤48)
  have co : balanced 2 3 12 48=true := by decide
  have gain : R.s (12*6^n)+17≤R.s (48*6^n-1)+2 := by
    rw [scaled,prior (by decide : 0<48),digEq 12 (by decide),digEq 47 (by decide)]
    change 2+17≤7+5*n+2
    omega
  obtain ⟨w,r⟩ := twelve (div36 _ hn) (div36 _ hn) (by omega)
    (scaleEq n co) gain (by rw [scaled,digEq 12 (by decide)];decide) early (pathMark path tag)
  have liftA := transfer hn co (by decide : clean 12 6=true) (by decide : clean 48 9=true)
    (Nat.le_refl _) (Nat.le_refl _) (pathMark (path.trans r) tag) (fun m => a m)
  have third : Hit 2 i x (18*6^n) (57*6^n) :=
    (liftA.pre (path.trans r)).loosen (by omega) (by omega)
  have turn := third.enter hn (by decide : test 0 2 18 57=true) (by omega) (by decide : 54≤57)
  have liftB := turn.move hn tag (by decide : balanced 2 3 18 54=true)
    (by decide : clean 18 6=true) (by decide : clean 54 15=true)
    (Nat.le_refl _) (Nat.le_refl _) (fun t v m => b (by omega) v m)
  have fourth : Hit 2 i x (24*6^n) (69*6^n) := liftB.loosen (by omega) (by omega)
  have last := fourth.lower hn (by decide : test 0 2 24 69=true) (by decide : 66+3≤69)
  have done := fast (l:=1) last hn tag (by decide) (by decide) (by decide) (by decide)
  exact done.loosen (by omega) (by omega)

theorem twoThirds (hn : 2≤n) : C (6^n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=1
    · subst n;exact fun t s h => baseC t s h
    obtain ⟨a,b⟩ := pair (by omega : 2≤n)
    exact stepC (by omega) a b (ih (by omega))

end Classification.Six.Half
