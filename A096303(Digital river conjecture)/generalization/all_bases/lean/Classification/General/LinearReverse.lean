import Classification.General.LinearComparison
import Classification.General.Reverse

/-! Apply the unit-stride comparison estimate directly to reverse segments. -/

namespace Classification.General.Reverse

variable {b K C H lo hi t : Nat} {A : Int} {x : Nat → Nat}

private theorem reverse_steps (seg : Segment b A H lo hi x) (ht : lo ≤ t) :
    ∀ i, i < hi-t → Mass.ComparisonStep b H A (t + (hi-t-1-i))
      (x (hi-i)) (x (hi-(i+1))) := by
  intro i hi'
  have back : hi-(i+1)+1 = hi-i := by omega
  have clock : t + (hi-t-1-i) = hi-(i+1) := by omega
  have hs := seg (hi-(i+1)) (by omega) (by omega)
  rw [back] at hs
  rw [clock]
  exact hs

/-- A bound in terms of the number of steps from the upper input. The
absolute location of the segment does not enter the constant. -/
theorem Segment.linear_of_price {z : Mass.Weight} (seg : Segment b A H lo hi x)
    (hb : 2 ≤ b) (hz : z.Valid) (hgeom : 2 * z.q^(b-1) ≤ Mass.geom z b)
    (hK : 16*(b-1)*(K+1) ≤ 2^K) (price : Mass.ComparisonPrice z b K C A)
    (start : x hi ≤ H) (ht : lo ≤ t) (ht' : t ≤ hi) :
    x t ≤ b^(C+1) * (H + (hi-t)) := by
  have h := Mass.linear_comparison_of_price (x := fun i => x (hi-i))
    hb hz hgeom hK price (Mass.UnitClocks.reverse t (hi-t)) start
    (reverse_steps seg ht) (Nat.le_refl _)
  dsimp only at h
  rwa [show hi-(hi-t) = t by omega] at h

theorem segment_linear (hb : 3 ≤ b) (A : Int) :
    ∃ C : Nat, ∀ {H lo hi : Nat} {x : Nat → Nat}, Segment b A H lo hi x → x hi ≤ H →
      ∀ t, lo ≤ t → t ≤ hi → x t ≤ C * (H + (hi-t)) := by
  obtain ⟨C, bound⟩ := Mass.linear_reverse hb A
  refine ⟨C, ?_⟩
  intro H lo hi x seg start t ht ht'
  have h := bound H (hi-t) t (fun i => x (hi-i)) start (reverse_steps seg ht) _ (Nat.le_refl _)
  dsimp only at h
  rwa [show hi-(hi-t) = t by omega] at h

end Classification.General.Reverse
