import Classification.General.PeakCheck
import Classification.General.PeakWord
import Classification.General.PeakLift

/-! Finite upper-word rotations and the uniform linear peak bound.
Testing a class modulo gcd(ℓ,b^4) also covers each finer group in it. -/
namespace Classification.General.PeakWord

open Matched

def rotationCheck (b x ell g : Nat) (a : Int) : Bool :=
  let count := Nat.gcd ell (b^4)
  (List.range ell).all fun k =>
    if k%count = g%count then check b a ↑(2^k*x : Nat) else true

variable {r : Obstruction.Row} {g : Nat} {a : Int}

theorem rotationCheck_sound (hr : r ∈ Obstruction.rows) (ha : a ≤ 1)
    (ok : rotationCheck r.b r.x r.ell g a = true) : Rotations r g a := by
  intro k hk same
  unfold rotationCheck at ok
  have h := List.all_eq_true.mp ok k (List.mem_range.mpr hk)
  unfold fourGroups at same
  rw [if_pos same] at h
  exact check_sound (Obstruction.row_radix hr).1 ha h

theorem Rotations.linear (words : Rotations r g a) (hr : r ∈ Obstruction.rows) (ha : a ≤ 1) :
    ∀ {c : Int}, c ≤ a → PeakAt r.b c (2*r.b^21) (Group r g) := by
  intro c hc p lo hi x le seg ok phase
  exact SmallPeak.linear (words.small_peak hr ha) (Obstruction.row_radix hr).1 ha
    (fun _ hj => rotates_group hr hj g) hc le seg ok phase

theorem peak_of_rotationCheck (hr : r ∈ Obstruction.rows) (ha : a ≤ 1)
    (ok : rotationCheck r.b r.x r.ell g a = true) :
    ∃ K, PeakAt r.b a K (Group r g) :=
  peak_of_small hr ha ((rotationCheck_sound hr ha ok).small_peak hr ha)

end Classification.General.PeakWord
