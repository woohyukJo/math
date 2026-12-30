import Classification.General.PeakSkipRun
import Classification.General.PeakRotations

/-! Execute the two short checks once, then test each rotation using
the accelerated cell run. Only the period-reduced exponents are computed. -/

namespace Classification.General.PeakWord

open Matched

def referenceTests (b : Nat) (a ref : Int) : Bool :=
  decide (ref ≤ a) && shortTest b a ref && shortTest b a (a - ↑(2*(b-1) : Nat))

def rotationPhase (b x ell k j : Nat) : Int := ↑(2^((j*b^2+k)%ell) * x : Nat)

def skipRotations (b x ell g : Nat) (a ref : Int) : Bool :=
  let count := Nat.gcd ell (b^4)
  (List.range ell).all fun k =>
    if k%count = g%count then
      decide (skipResult b a ref (rotationPhase b x ell k) ≤ floor b a)
    else true

def skipRotationCheck (b x ell g : Nat) (a ref : Int) : Bool :=
  referenceTests b a ref && skipRotations b x ell g a ref

variable {b g : Nat} {a ref : Int} {r : Obstruction.Row}

theorem referenceTests_sound (hb : 11 ≤ b) (ha : a ≤ 1)
    (ok : referenceTests b a ref = true) : SkipChecks b a ref := by
  simp only [referenceTests, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact SkipChecks.of_tests hb ha ok.1.1 ok.1.2 ok.2

theorem rotationPhase_sound (hr : r ∈ Obstruction.rows) (k : Nat) :
    CellPhases r.b ↑(2^k * r.x : Nat) (rotationPhase r.b r.x r.ell k) := by
  intro j _
  rw [rotationPhase, ← Int.ofNat_emod, return_mod (Obstruction.row_period hr).hit,
      Int.ofNat_emod, Nat.pow_add, Nat.mul_assoc, Int.ofNat_mul (2^(j*r.b^2)),
      Int.natCast_pow, Int.ofNat_two]

/-- The reference tests may be shared across the groups and rows of
a fixed base whenever the outer and reference coefficients agree. -/
theorem skipRotations_sound (hr : r ∈ Obstruction.rows) (checks : SkipChecks r.b a ref)
    (ok : skipRotations r.b r.x r.ell g a ref = true) : Rotations r g a := by
  intro k hk same
  unfold skipRotations at ok
  have h := List.all_eq_true.mp ok k (List.mem_range.mpr hk)
  unfold fourGroups at same
  rw [if_pos same, decide_eq_true_eq] at h
  exact checks.sound (rotationPhase_sound hr k) h

theorem skipRotationCheck_sound (hr : r ∈ Obstruction.rows) (ha : a ≤ 1)
    (ok : skipRotationCheck r.b r.x r.ell g a ref = true) : Rotations r g a := by
  obtain ⟨refs, runs⟩ := Bool.and_eq_true_iff.mp ok
  exact skipRotations_sound hr (referenceTests_sound (Obstruction.row_radix hr).1 ha refs) runs

/-- The executable skip check is sufficient for the same infinite peak
estimate as evaluation of the full word, including all lower coefficients. -/
theorem peak_of_skipRotationCheck (hr : r ∈ Obstruction.rows) (ha : a ≤ 1)
    (ok : skipRotationCheck r.b r.x r.ell g a ref = true) :
    ∀ {c : Int}, c ≤ a → PeakAt r.b c (2*r.b^21) (Group r g) := by
  intro c le p lo hi x span seg allow tags
  exact (skipRotationCheck_sound hr ha ok).linear hr ha le span seg allow tags

end Classification.General.PeakWord
