/- An alternative, specification-level interface to the main theorem.
   Run with "lake env lean Audit.lean" after building Nonary. -/
import Nonary

namespace NonaryAudit

/-- A digit sum specified by appending one digit. -/
def DigitSum9 (d : Nat → Nat) : Prop :=
  d 0 = 0 ∧ ∀ n r : Nat, r < 9 → d (9*n+r) = d n + r

/-- Successive terms, using the previous term on the right. -/
def river (d : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => river d x i + d (river d x i)

theorem unique (d : Nat → Nat) (hd : DigitSum9 d) : d = Nonary.s := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · subst x; exact hd.1.trans Nonary.s_zero.symm
    have split := hd.2 (x/9) (x%9) (by omega)
    rw [show 9*(x/9)+x%9=x by omega, ih (x/9) (by omega)] at split
    exact split.trans (Nonary.s_eq x).symm

theorem terms (x i : Nat) : river Nonary.s x i = Nonary.iter Nonary.F i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [river, ih, Nonary.iter_add Nonary.F i 1 x]
    rfl

/-- The base-nine instance of the general digital river conjecture. -/
theorem gdrc9 (d : Nat → Nat) (hd : DigitSum9 d)
    (x y : Nat) (hx : 0 < x) (hy : 0 < y) :
    (∃ i j : Nat, river d x i = river d y j) ↔
    (∃ i j : Nat, (2^i*x) % (9-1) = (2^j*y) % (9-1)) := by
  constructor
  · intro _
    exact ⟨3, 3, by change (8*x)%8=(8*y)%8; omega⟩
  · intro _
    obtain ⟨i,j,h⟩ := Nonary.pairwise x y hx hy
    exact ⟨i,j, by rw [unique d hd, terms, terms, h]⟩

theorem existsDigitSum : ∃ d, DigitSum9 d :=
  ⟨Nonary.s, Nonary.s_zero, Nonary.s_digit⟩

open Nonary

def shifted (w : Nat → Nat) (d x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => shifted w d x i + w (shifted w d x i) + d

theorem shiftedTerms (d x i : Nat) : shifted s d x i = iter (T d) i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [shifted,ih,iter_add (T d) i 1 x]
    rfl

theorem allDrifts (w : Nat → Nat) (hw : DigitSum9 w)
    (d x y : Nat) (hx : 0<d ∨ 0<x) (hy : 0<d ∨ 0<y) :
    ∃ i j : Nat, shifted w d x i = shifted w d y j := by
  obtain ⟨i,j,e⟩ := driftPair d x y hx hy
  exact ⟨i,j,by rw [unique w hw,shiftedTerms,shiftedTerms,e]⟩

#print axioms gdrc9
#print axioms existsDigitSum
#print axioms allDrifts

end NonaryAudit
