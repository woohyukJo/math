/- An alternative, specification-level interface to the main theorem.
   Run with "lake env lean Audit.lean" after building Ternary. -/
import Ternary

namespace RiverAudit

/-- A digit sum specified by appending one trit. -/
def DigitSum3 (d : Nat → Nat) : Prop :=
  d 0 = 0 ∧ ∀ n r : Nat, r < 3 → d (3*n+r) = d n + r

/-- Successive terms, using the previous term on the right. -/
def river (d : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => river d x i + d (river d x i)

theorem unique (d : Nat → Nat) (hd : DigitSum3 d) : d = Ternary.s := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · subst x; exact hd.1.trans Ternary.s_zero.symm
    have split := hd.2 (x/3) (x%3) (by omega)
    rw [show 3*(x/3)+x%3=x by omega, ih (x/3) (by omega)] at split
    exact split.trans (Ternary.s_eq x).symm

theorem terms (x i : Nat) : river Ternary.s x i = Ternary.iter Ternary.F i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [river, ih, Ternary.iter_add Ternary.F i 1 x]
    rfl

/-- The base-three instance of the general digital river conjecture. -/
theorem gdrc3 (d : Nat → Nat) (hd : DigitSum3 d)
    (x y : Nat) (hx : 0 < x) (hy : 0 < y) :
    (∃ i j : Nat, river d x i = river d y j) ↔
    (∃ i j : Nat, (2^i*x) % (3-1) = (2^j*y) % (3-1)) := by
  constructor
  · intro _
    exact ⟨1, 1, by simp only [Nat.pow_one]; omega⟩
  · intro _
    obtain ⟨i,j,h⟩ := Ternary.pairwise x y hx hy
    exact ⟨i,j, by rw [unique d hd, terms, terms, h]⟩

theorem existsDigitSum : ∃ d, DigitSum3 d :=
  ⟨Ternary.s, Ternary.s_zero, Ternary.s_trit⟩

open Ternary

/-- A fixed drift can be absorbed into the prefix. Only the pair
    consisting of zero drift and a zero start is excluded. -/
theorem driftCover (b n : Nat) :
    ∃ J, ∀ x ≤ n, (0 < b ∨ 0 < x) → Reaches b x J := by
  let r := b+n
  let h := scale (r+1)
  have high : 1094+(b+n+1) ≤ h := scaleLower (r+1)
  have large := linear h (by omega)
  have arr : Arrival h := arrive (by omega) (through r) (lastBounds r)
  obtain ⟨J,hJ,hit⟩ := localCertificate h (by omega) arr (signed r).2
  let L := 2*h+2
  let d := drift h
  have hd : b < d := by unfold d drift; omega
  let P := ones (d-b)
  obtain ⟨weight,small,lower⟩ := ones_spec (d-b)
  have grow := grows L
  let N := P * 3^L
  have bound : n ≤ N := by
    have t : 3^L ≤ N := Nat.le_mul_of_pos_left _ (by unfold P; omega)
    unfold L at *
    omega
  refine ⟨N+J, ?_⟩
  intro x hx hp
  have digitBound (i : Nat) (lt : i < N) : s i + b ≤ 2*(d+L)+1 := by
    have t : i < 3^(d-b+L) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_right _ (Nat.le_of_lt small))
    have := s_le_of_lt_pow _ _ t
    omega
  obtain ⟨u,hu,hr⟩ := entry hp (Nat.le_trans hx bound) digitBound
  have eq : b + s P = d := by unfold P; omega
  have loc : Reaches (b+s P) u J := by rw [eq]; exact hit u hu
  exact reaches_trans hr (reaches_prefix loc hJ)

#print axioms gdrc3
#print axioms existsDigitSum
#print axioms driftCover

end RiverAudit
