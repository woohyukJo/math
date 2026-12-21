import Classification.Chain

namespace Classification
open ZeroCycle.Short

variable {b m p d x y a : Nat} {l : Nat → Nat}

theorem CycleTable.finish (t : CycleTable m l p) (hb : 2≤b)
    (hf : b-1=2^a*m) (odd : m%2=1)
    (nonzero : ∀ r, 0<r → r<m → OneLabel b d m l (l r)) :
    ExactCycles b m d := by
  have hm : 0<m := by omega
  have dvd : m ∣ b-1 := hf ▸ Nat.dvd_mul_left _ _
  intro x y hx hy
  refine ⟨fun e => e.cycle hb dvd,fun c => ?_⟩
  have h := (t.cycle hm _ _).mp c
  by_cases z : (x+d)%m=0
  · rw [z] at h
    have zy : (y+d)%m=0 := by
      apply Classical.byContradiction
      intro ne
      apply t.covers ⟨0,hm⟩ ⟨(y+d)%m,Nat.mod_lt _ hm⟩ h
      intro i
      change 2^i.val*0%m≠(y+d)%m
      simpa only [Nat.mul_zero,Nat.zero_mod] using Ne.symm ne
    exact (oddClass b hb d a m x y hf odd hx hy (Nat.dvd_of_mod_eq_zero z)).mpr
      (Nat.dvd_of_mod_eq_zero zy)
  exact nonzero _ (by omega : 0<(x+d)%m) (Nat.mod_lt _ hm) _ _ hx hy rfl h.symm

abbrev Blocks (b d a m : Nat) (l : Nat → Nat) (c : Nat)
    (hb : 6≤b := by decide) (ub : b≤16 := by decide) :=
  Gate.FourBlocks (radix b hb ub) d a m l c

theorem sixFromNonzero (h : OneLabel 6 d 5 unitLabel 1) : ExactCycles 6 5 d := by
  apply table6.finish (a:=0) (by decide) (by decide) (by decide)
  intro r hr _
  simpa only [unitLabel,if_neg (Nat.ne_of_gt hr)] using h

theorem sevenFromBlocks (h : Blocks 7 d 1 3 unitLabel 1) : ExactCycles 7 3 d := by
  apply table7.finish (a:=1) (by decide) (by decide) (by decide)
  intro r hr _
  rw [show unitLabel r=1 by unfold unitLabel;split <;> omega]
  exact Gate.fromChains (radix 7 (by decide) (by decide)) table7 (by decide) (by decide) h

theorem octalFromBlocks (u : Blocks 8 d 2 7 octLabel 1) (v : Blocks 8 d 1 7 octLabel 3) :
    ExactCycles 8 7 d := by
  apply table8.finish (a:=0) (by decide) (by decide) (by decide)
  intro r hr _
  have labels : octLabel r=1 ∨ octLabel r=3 := by
    unfold octLabel
    split <;> first | omega | (split <;> omega)
  rcases labels with h|h
  · rw [h]
    exact Gate.fromChains (radix 8 (by decide) (by decide)) table8 (by decide) (by decide) u
  rw [h]
  exact Gate.fromChains (radix 8 (by decide) (by decide)) table8 (by decide) (by decide) v

theorem decimalFromBlocks (u : Blocks 10 d 2 9 decLabel 1)
    (v : OneLabel 10 d 9 decLabel 3) : ExactCycles 10 9 d := by
  apply table10.finish (a:=0) (by decide) (by decide) (by decide)
  intro r hr lt
  have labels : ∀ z : Fin 9, 0<z.val → decLabel z.val=1 ∨ decLabel z.val=3 := by decide
  rcases labels ⟨r,lt⟩ hr with h|h
  · change decLabel r=1 at h
    rw [h]
    exact Gate.fromChains (radix 10 (by decide) (by decide)) table10 (by decide) (by decide) u
  change decLabel r=3 at h
  rw [h];exact v

theorem decimalOfExact (h : ExactCycles 10 9 d) (hx : Permitted d x) (hy : Permitted d y) :
    Meet 10 d x y ↔ Nat.gcd (x+d) 9=Nat.gcd (y+d) 9 := by
  rw [h x y hx hy,table10.cycle (by decide),decimalLabel,decimalLabel]

def ThreeSeparate (b d : Nat) := ∃ x y z, 0<x ∧ 0<y ∧ 0<z ∧
  ¬ Meet b d x y ∧ ¬ Meet b d x z ∧ ¬ Meet b d y z

theorem CycleTable.separate (t : CycleTable m l p) (hb : 2≤b) (dvd : m ∣ b-1)
    (h : 3<m) (u : l 0≠l 1) (v : l 0≠l 3) (w : l 1≠l 3) (d : Nat) :
    ThreeSeparate b d := by
  obtain ⟨x,hx,ex⟩ := labelWitness (m:=m) d 0 (by omega)
  obtain ⟨y,hy,ey⟩ := labelWitness (m:=m) d 1 (by omega)
  obtain ⟨z,hz,ez⟩ := labelWitness (m:=m) d 3 h
  refine ⟨x,y,z,hx,hy,hz,?_,?_,?_⟩
  · intro a;apply u;rw [← ex,← ey];exact a.label hb (by omega) dvd t
  · intro a;apply v;rw [← ex,← ez];exact a.label hb (by omega) dvd t
  intro a;apply w;rw [← ey,← ez];exact a.label hb (by omega) dvd t

theorem octalLower (d : Nat) : ThreeSeparate 8 d :=
  table8.separate (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d

theorem decimalLower (d : Nat) : ThreeSeparate 10 d :=
  table10.separate (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d

end Classification
