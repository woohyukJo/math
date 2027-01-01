import Classification.General.PreTerminalStabilize

/-! The finite-cover argument also gives exact stabilization and
permutations. In the first application, a usable predecessor is
required in the relation itself. In the second, a successor is
the same mark at the next order. -/
namespace Classification.General.PreTag
open PreTerminal

variable {b k L U N : Nat} {d g : Int} {allow : Int → Prop}
    {P : Mark → Prop} {R : Mark → Mark → Prop} {c y z : Mark}

/-- On a finitely covered set a partial function hitting the whole
set cannot have two predecessors of the same output. Omitting one
of them would give a surjection with a missing input. -/
theorem no_collision (finite : ∃ xs, Cover (fun _ => P) 0 xs)
    (functional : ∀ x u v, R x u → R x v → u=v)
    (onto : ∀ v, P v → ∃ x, P x ∧ R x v)
    (left : P c) (right : P y) (one : R c z) (two : R y z) : c=y := by
  by_cases eq : c=y
  · exact eq
  let restricted := fun (_ : Nat) x v => x ≠ c ∧ R x v
  have step (j : Nat) (_ : 0 ≤ j) (v : Mark) (hv : P v) :
      ∃ x, P x ∧ True ∧ restricted j x v := by
    obtain ⟨x,px,edge⟩ := onto v hv
    by_cases bad : x=c
    · subst x
      have same := functional c v z edge one
      subst v
      exact ⟨y,right,trivial,Ne.symm eq,two⟩
    exact ⟨x,px,trivial,bad,edge⟩
  obtain ⟨H,_,all⟩ := successors (M:=fun _ _ => True) (R:=restricted) finite
    (fun _ _ x u v l r => functional x u v l.2 r.2) step (fun _ _ _ a _ => a)
  obtain ⟨_,_,bad,_⟩ := all H (Nat.le_refl _) c left
  exact False.elim (bad rfl)

structure Permutes (b : Nat) (g : Int) (k : Nat) (P : Mark → Prop) : Prop where
  next : ∀ c, P c → ∃ y, P y ∧ Link b g k c y
  prev : ∀ y, P y → ∃ c, P c ∧ Link b g k c y
  injective : ∀ {c y z}, P c → P y → Link b g k c z → Link b g k y z → c=y

structure Fixed (b : Nat) (g : Int) (allow : Int → Prop) (L U N : Nat)
    (P : Mark → Prop) : Prop where
  same : ∀ k ≥ N, ∀ c, P c ↔ Record b g allow L U k c
  turn : ∀ k ≥ N, Permutes b g k P
  tight : ∀ k ≥ N, ∀ c, P c → Tight b U k c

theorem freeze (all : ∀ k ≥ N, Stage b g d allow L U k) :
    ∃ H ≥ N, ∃ P, Fixed b g allow L U H P := by
  let Q := Record b g allow L U
  let edge := fun k x y => Tight b U k x ∧ Link b g k x y
  obtain ⟨I,start,live⟩ := successors (P:=Q) (M:=Tight b U) (R:=edge)
    (all N (Nat.le_refl _)).finite (fun _ _ _ _ _ l r => Link.unique l.2 r.2)
    (fun k hk y py => by
      obtain ⟨x,px,t,e⟩ := (all k hk).predecessor py
      exact ⟨x,px,t,t,e⟩)
    (fun k hk _ => (all k hk).inheritMark)
  have tight (k : Nat) (hk : I ≤ k) (x : Mark) (px : Q k x) : Tight b U k x := by
    obtain ⟨_,_,ok,_⟩ := live k hk x px
    exact ok
  have down (k : Nat) (hk : I ≤ k) (x : Mark) (px : Q (k+1) x) : Q k x :=
    (all k (by omega)).inheritMark px (tight (k+1) (by omega) x px)
  let equal := fun k x y => x=y ∧ Q (k+1) y
  obtain ⟨H,large,keep⟩ := successors (P:=Q) (M:=fun _ _ => True) (R:=equal)
    (all I start).finite (fun _ _ _ _ _ l r => l.1.symm.trans r.1)
    (fun k hk y py => ⟨y,down k hk y py,trivial,rfl,py⟩) (fun k hk y py _ => down k hk y py)
  have same (k : Nat) (hk : H ≤ k) (x : Mark) : Q H x ↔ Q k x := by
    obtain ⟨j,rfl⟩ := Nat.le.dest hk
    clear hk
    induction j with
    | zero => exact Iff.rfl
    | succ j ih =>
      refine ih.trans ⟨?_,down (H+j) (by omega) x⟩
      intro px
      obtain ⟨y,_,eq,more⟩ := keep (H+j) (by omega) x px
      rwa [eq]
  refine ⟨H,by omega,Q H,same,?_,fun k hk x px => tight k (by omega) x ((same k hk x).mp px)⟩
  intro k hk
  have onto (y : Mark) (py : Q H y) : ∃ x, Q H x ∧ Link b g k x y := by
    obtain ⟨x,px,_,e⟩ := (all k (by omega)).predecessor ((same (k+1) (by omega) y).mp py)
    exact ⟨x,(same k hk x).mpr px,e⟩
  obtain ⟨xs,cover⟩ := (all H (by omega)).finite
  refine ⟨?_,onto,fun {_ _ _} => no_collision (P:=Q H) (R:=Link b g k)
    ⟨xs,cover⟩ (fun _ _ _ => Link.unique) onto⟩
  intro x px
  obtain ⟨y,py,_,e⟩ := live k (by omega) x ((same k hk x).mp px)
  exact ⟨y,(same k hk y).mpr py,e⟩

end Classification.General.PreTag
