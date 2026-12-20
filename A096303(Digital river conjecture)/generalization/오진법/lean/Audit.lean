/- An alternative, specification-level interface to the main theorem.
   Run with "lake env lean Audit.lean" after building Quinary. -/
import Quinary

namespace QuinaryAudit

/-- A digit sum specified by appending one digit. -/
def DigitSum5 (d : Nat → Nat) : Prop :=
  d 0 = 0 ∧ ∀ n r : Nat, r < 5 → d (5*n+r) = d n + r

/-- Successive terms, using the previous term on the right. -/
def river (d : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => river d x i + d (river d x i)

theorem unique (d : Nat → Nat) (hd : DigitSum5 d) : d = Quinary.s := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · subst x; exact hd.1.trans Quinary.s_zero.symm
    have split := hd.2 (x/5) (x%5) (by omega)
    rw [show 5*(x/5)+x%5=x by omega, ih (x/5) (by omega)] at split
    exact split.trans (Quinary.s_eq x).symm

theorem terms (x i : Nat) : river Quinary.s x i = Quinary.iter Quinary.F i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [river, ih, Quinary.iter_add Quinary.F i 1 x]
    rfl

/-- The base-five instance of the general digital river conjecture. -/
theorem gdrc5 (d : Nat → Nat) (hd : DigitSum5 d)
    (x y : Nat) (hx : 0 < x) (hy : 0 < y) :
    (∃ i j : Nat, river d x i = river d y j) ↔
    (∃ i j : Nat, (2^i*x) % (5-1) = (2^j*y) % (5-1)) := by
  constructor
  · intro _
    exact ⟨2, 2, by change (4*x)%4=(4*y)%4; omega⟩
  · intro _
    obtain ⟨i,j,h⟩ := Quinary.pairwise x y hx hy
    exact ⟨i,j, by rw [unique d hd, terms, terms, h]⟩

theorem existsDigitSum : ∃ d, DigitSum5 d :=
  ⟨Quinary.s, Quinary.s_zero, Quinary.s_digit⟩

open Quinary

/-- A fixed drift can be absorbed into the prefix. Only the pair
    consisting of zero drift and a zero start is excluded. -/
theorem driftCover (b n : Nat) :
    ∃ J, ∀ x ≤ n, (0 < b ∨ 0 < x) → Reaches b x J := by
  let r := b+n
  let h := scale (r+1)
  have high : 750+(b+n+1) ≤ h := scaleLower (r+1)
  have large := linear h (by omega)
  have arr : Arrival h := arrive (by omega) (through r) (lastBounds r)
  obtain ⟨J,hJ,hit⟩ := localCertificate h (by omega) arr (signed r).2
  let L := 2*h+2
  let d := drift h
  have hd : b < d := by unfold d drift; omega
  let P := ones (d-b)
  obtain ⟨weight,small,lower⟩ := ones_spec (d-b)
  have grow := grows L
  let N := P * 5^L
  have bound : n ≤ N := by
    have t : 5^L ≤ N := Nat.le_mul_of_pos_left _ (by unfold P; omega)
    unfold L at *
    omega
  refine ⟨N+J, ?_⟩
  intro x hx hp
  have digitBound (i : Nat) (lt : i < N) : s i + b ≤ 4*(d+L)+1 := by
    have t : i < 5^(d-b+L) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_right _ (Nat.le_of_lt small))
    have := s_le_of_lt_pow _ _ t
    omega
  obtain ⟨u,hu,hr⟩ := entry hp (Nat.le_trans hx bound) digitBound
  have eq : b + s P = d := by unfold P; omega
  have loc : Reaches (b+s P) u J := by rw [eq]; exact hit u hu
  exact reaches_trans hr (reaches_prefix loc hJ)

#print axioms gdrc5
#print axioms existsDigitSum
#print axioms driftCover

end QuinaryAudit
