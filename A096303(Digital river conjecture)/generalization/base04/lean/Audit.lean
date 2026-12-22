/- An alternative, specification-level interface to the main theorem.
   Run with "lake env lean Audit.lean" after building Quaternary. -/
import Quaternary

namespace QuaternaryAudit

/-- A digit sum specified by appending one digit. -/
def DigitSum4 (d : Nat → Nat) : Prop :=
  d 0 = 0 ∧ ∀ n r : Nat, r < 4 → d (4*n+r) = d n + r

/-- Successive terms, using the previous term on the right. -/
def river (d : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => river d x i + d (river d x i)

theorem unique (d : Nat → Nat) (hd : DigitSum4 d) : d = Quaternary.s := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · subst x; exact hd.1.trans Quaternary.s_zero.symm
    have split := hd.2 (x/4) (x%4) (by omega)
    rw [show 4*(x/4)+x%4=x by omega, ih (x/4) (by omega)] at split
    exact split.trans (Quaternary.s_eq x).symm

theorem terms (x i : Nat) : river Quaternary.s x i = Quaternary.iter Quaternary.F i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [river, ih, Quaternary.iter_add Quaternary.F i 1 x]
    rfl

open Quaternary

def share (d : Nat → Nat) (x y : Nat) := ∃ i j : Nat, river d x i = river d y j

theorem share_eq (d : Nat → Nat) (hd : DigitSum4 d) : share d = Meet := by
  funext x y
  simp only [share,Meet,unique d hd,terms]

theorem existsDigitSum : ∃ d, DigitSum4 d :=
  ⟨s,s_zero,s_digit⟩

theorem lowerBound (d : Nat → Nat) (hd : DigitSum4 d) : ¬share d 1 3 := by
  rw [share_eq d hd]; exact lower

theorem upperBound (d : Nat → Nat) (hd : DigitSum4 d) :
    ∃ a b c, 0<a ∧ 0<b ∧ 0<c ∧ ∀ x, 0<x → share d x a ∨ share d x b ∨ share d x c := by
  rw [share_eq d hd]; exact threeCover

theorem gdrc4_iff (d : Nat → Nat) (hd : DigitSum4 d) :
    (∀ x y, 0<x → 0<y → (share d x y ↔ ∃ i j : Nat, (2^i*x)%3=(2^j*y)%3)) ↔
    ∀ n : Nat, ∃ r ≥ n, share d (X r) (X r+1) := by
  rw [share_eq d hd]; exact criterion

#print axioms existsDigitSum
#print axioms lowerBound
#print axioms upperBound
#print axioms gdrc4_iff
end QuaternaryAudit

namespace QuaternaryAudit
open Quaternary

def flow (d : Nat → Nat) (c x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => flow d c x i + d (flow d c x i) + c

theorem driftTerms (c x i : Nat) : flow s c x i = iter (T c) i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [flow,ih,iter_succ']
    rfl

theorem drift (d : Nat → Nat) (hd : DigitSum4 d) (c x y : Nat) (hx : 0<x ∨ 0<c) (hy : 0<y ∨ 0<c) :
    (∃ i j : Nat, flow d c x i = flow d c y j) ↔ (3 ∣ x+c ↔ 3 ∣ y+c) := by
  simp only [unique d hd,driftTerms,Nat.dvd_iff_mod_eq_zero]
  exact driftStatement _ _ _ hx.symm hy.symm

theorem exactTwo (d : Nat → Nat) (hd : DigitSum4 d) :
    (¬share d 1 3) ∧ ∀ x, 0<x → share d x 1 ∨ share d x 3 := by
  rw [share_eq d hd]
  refine ⟨lower,?_⟩
  intro x hx
  by_cases h : x%3=0
  · exact .inr ((statement _ _ hx (by decide)).mpr ((labels _ _).mpr (by omega)))
  exact .inl ((statement _ _ hx (by decide)).mpr ((labels _ _).mpr (by omega)))

#print axioms drift
#print axioms exactTwo
end QuaternaryAudit
