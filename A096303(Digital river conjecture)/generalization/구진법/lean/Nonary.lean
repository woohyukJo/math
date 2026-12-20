import Nonary.Blocks
import Nonary.Last
import Nonary.Induction

namespace Nonary
/-- A fixed drift can be absorbed into the prefix. Only the pair
    consisting of zero drift and a zero start is excluded. -/
theorem driftCover (b n : Nat) :
    ∃ J, ∀ x ≤ n, (0 < b ∨ 0 < x) → Reaches b x J := by
  let r := b+n
  let h := scale (r+1+1)
  have high : 800+(b+n+1+1) ≤ h := scaleLower (r+1+1)
  have large := linear h (by omega)
  have arr : Arrival h := arrive (by omega) (through r) (lastBounds r)
  obtain ⟨J,hJ,hit⟩ := localCertificate h (by omega) arr (signed (r+1)).2
  let L := 2*h+2
  let d := drift h
  have hd : b < d := by unfold d drift; omega
  let P := ones (d-b)
  obtain ⟨weight,small,lower⟩ := ones_spec (d-b)
  have grow := grows L
  let N := P * 9^L
  have bound : n ≤ N := by
    have t : 9^L ≤ N := Nat.le_mul_of_pos_left _ (by unfold P; omega)
    unfold L at *
    omega
  refine ⟨N+J, ?_⟩
  intro x hx hp
  have digitBound (i : Nat) (lt : i < N) : s i + b ≤ 8*(d+L)+1 := by
    have t : i < 9^(d-b+L) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_right _ (Nat.le_of_lt small))
    have := s_le_of_lt_pow _ _ t
    omega
  obtain ⟨u,hu,hr⟩ := entry hp (Nat.le_trans hx bound) digitBound
  have eq : b + s P = d := by unfold P; omega
  have loc : Reaches (b+s P) u J := by rw [eq]; exact hit u hu
  exact reaches_trans hr (reaches_prefix loc hJ)

/-- Arbitrary nonnegative constant drift. A zero start requires positive drift. -/
theorem driftPair (d x y : Nat) (hx : 0<d ∨ 0<x) (hy : 0<d ∨ 0<y) :
    ∃ i j : Nat, iter (T d) i x = iter (T d) j y := by
  obtain ⟨v,h⟩ := driftCover d (x+y)
  obtain ⟨i,l⟩ := h x (by omega) hx
  obtain ⟨j,r⟩ := h y (by omega) hy
  exact ⟨i,j,l.trans r.symm⟩

theorem pairwise (x y : Nat) (hx : 0<x) (hy : 0<y) : Meet x y :=
  driftPair 0 x y (.inr hx) (.inr hy)

theorem statement : Statement := fun x hx => pairwise x 1 hx (by decide)

end Nonary
