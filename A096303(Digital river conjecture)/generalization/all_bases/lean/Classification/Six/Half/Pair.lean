import Classification.Six.Half.Enter
import Classification.Six.Half.Finish

namespace Classification.Six.Half

def A (U : Nat) :=
  ∀ {x}, One.Mark 3 12 x → Hit 3 12 x (6*U) (9*U)

def B (U : Nat) :=
  ∀ {i x}, i≤12 → 3*U≤x → One.Mark 3 i x → Hit 3 i x (6*U) (15*U)

def C (U : Nat) :=
  ∀ {i x}, i≤12 → 4*U≤x → One.Mark 2 i x → Hit 2 i x (6*U) (12*U)

variable {n i x : Nat}

/-- In the passage from U to 6U the first full level 36U is
    already attained by 15U+2. -/
theorem early (hn : 2≤n) (a : A (6^n)) (b : B (6^n)) (tag : One.Mark 3 12 x) :
    Hit 3 12 x (15*6^n+2) (36*6^n) := by
  have first := (a tag).enter hn (by decide : test 0 3 6 9=true) (by omega) (by decide : 6≤9)
  have next := first.move hn tag (by decide : balanced 3 3 6 6=true)
    (by decide : clean 6 6=true) (by decide : clean 6 15=true)
    (Nat.le_refl _) (Nat.le_refl _) (fun t v m => b (by omega) v m)
  have second : Hit 3 12 x (12*6^n) (21*6^n) := next.loosen (by omega) (by omega)
  have input := second.lower hn (by decide : test 0 3 12 21=true) (by decide : 18+3≤21)
  have done := fast (l:=3) input hn tag (by decide) (by decide) (by decide) (by decide)
  exact done.loosen (by omega) (by omega)

theorem stepA (hn : 2≤n) (a : A (6^n)) (b : B (6^n)) : A (6^(n+1)) := by
  intro x tag
  have e := early hn a b tag
  have p := e.enter hn (by decide : test 1 3 18 36=true) (by omega) (by decide : 36≤36)
  rw [Nat.sub_self,Nat.zero_mul] at p
  have r := finish (l:=18) hn tag p (by decide : balanced 3 1 18 36=true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [Nat.pow_succ']
  exact r.loosen (by omega) (by omega)

theorem stepB (hn : 2≤n) (b : B (6^n)) : B (6^(n+1)) := by
  intro i x time low tag
  have sz : 36≤6^n := R.pow_mono hn
  rw [Nat.pow_succ'] at low ⊢
  have s := launch (q:=18) (l:=3) hn time (by omega) tag (by decide) (by decide) (by decide)
  have h : Hit 3 i x (3*6^n+2) (36*6^n) := s.loosen (by omega) (by omega)
  have p := h.enter hn (by decide : test 0 3 3 36=true) (by omega) (by decide : 36≤36)
  rw [Nat.sub_self,Nat.zero_mul] at p
  have first := finish (l:=3) hn tag p (by decide : balanced 3 1 3 36=true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have e : Hit 3 i x (6*6^n) (39*6^n) := first.loosen (by omega) (by omega)
  have input := e.enter hn (by decide : test 0 3 6 39=true) (by omega) (by decide : 36≤39)
  have next := input.move hn tag (by decide : balanced 3 3 6 36=true)
    (by decide : clean 6 6=true) (by decide : clean 36 15=true)
    (Nat.le_refl _) (Nat.le_refl _) (fun t v m => b (by omega) v m)
  have second : Hit 3 i x (12*6^n) (51*6^n) := next.loosen (by omega) (by omega)
  have mid := second.lower hn (by decide : test 0 3 12 51=true) (by decide : 48+3≤51)
  have jump := fast (l:=4) mid hn tag (by decide) (by decide) (by decide) (by decide)
  have top : Hit 3 i x (18*6^n) (72*6^n) := jump.loosen (by omega) (by omega)
  have r := top.enter hn (by decide : test 1 3 18 72=true) (by omega) (by decide : 72≤72)
  rw [Nat.sub_self,Nat.zero_mul] at r
  have done := finish (l:=18) hn tag r (by decide : balanced 3 2 18 72=true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact done.loosen (by omega) (by omega)

theorem pair (hn : 2≤n) : A (6^n) ∧ B (6^n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=1
    · subst n
      exact ⟨fun h => baseA h,fun t s h => baseB t s h⟩
    obtain ⟨a,b⟩ := ih (by omega)
    exact ⟨stepA (by omega) a b,stepB (by omega) b⟩

end Classification.Six.Half
