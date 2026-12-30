import Classification.General.TimingPortion
import Classification.General.ShiftedPortion
import Classification.General.LinearComparison

/-! An exact hit at a clock only o(P) beyond the deadline already has
a record within o(P) of the target at that deadline. On a final cell of
relative width b^(-p), the extra coefficient from removing the spatial
prefix is (b-1)*p, independent of the order of the target. -/
namespace Classification.General.PortionHit

variable {b : Nat}

theorem final_cell_cost (hb : 3 ≤ b) (A : Int) (p : Nat) :
    ∃ C : Nat, ∀ {h lo hi τ w t : Nat} {x : Nat → Nat}, p ≤ h →
      PortionHit b A (b^h) lo hi x τ w →
      b^(h-p) ≤ b^h - portionRecord (b^h) lo hi x t →
      b^(h-p) ≤ C*((b-1)*h+A.toNat+(hi-t)) := by
  obtain ⟨C, linear⟩ := Mass.linear_forward hb (A+↑((b-1)*p))
  refine ⟨C, ?_⟩
  intro h lo hi τ w t x hp hit gap
  have hb2 : 2 ≤ b := by omega
  let Q := b^(h-p)
  let Y := (b^p-1)*Q
  let J := (b-1)*h+A.toNat
  have width : Y+Q = b^h := by
    have pos := Nat.pow_pos (n := p) (by omega : 0 < b)
    rw [show Y+Q = (b^p-1+1)*Q by rw [Nat.succ_mul], Nat.sub_add_cancel pos]
    unfold Q
    rw [← Nat.pow_add, Nat.add_sub_of_le hp]
  have hQ : 0 < Q := Nat.pow_pos (by omega)
  change Q ≤ _ at gap
  have before : t < hi := by
    by_cases e : hi ≤ t
    · rw [hit.record_end e] at gap
      omega
    omega
  have low : x (max lo t) ≤ Y := by
    by_cases ht : lo ≤ t
    · rw [Nat.max_eq_right ht]
      have := hit.record_majorizes ht before
      omega
    rw [Nat.max_eq_left (by omega : t ≤ lo)]
    rw [hit.record_start (by omega)] at gap
    omega
  have := hit.nonempty
  have finish := hit.hit
  obtain ⟨l, hl, hl', small, above⟩ := hit.excess_start hb2 (Nat.le_max_left _ _)
    (by omega : max lo t ≤ hi) (Nat.le_refl _) (by omega : x (max lo t) ≤ Y+J)
    (Nat.le_refl _) (by omega)
  have exactSeg := hit.portion.restrict (by omega : lo ≤ l) (Nat.le_refl _)
  have hd : b^(h-p) ∣ Y := Nat.dvd_mul_left _ _
  have ht := hit.clock
  have seg := exactSeg.shift_prefixes hb2 (Nat.dvd_zero (b^h)) hd (Nat.zero_le _)
    (by omega) above (fun u hu hu' => by
      have := hit.below u (by omega) hu'
      change x u < Y+Q
      omega)
  have digitsY : digits b Y = (b-1)*p := by
    have dc := digits_complement hb2 p 0 (Nat.pow_pos (by omega))
    unfold Y Q
    rw [digits_shift hb2]
    simpa only [Nat.sub_zero, digits_zero, Nat.add_zero] using dc
  simp only [Nat.sub_zero, Matched.coefficient, digitsY, digits_zero, Int.ofNat_zero,
    Int.sub_zero] at seg
  let z := fun i => x (l+i)-Y
  have steps (i : Nat) (hi' : i < hi-l) :
      z (i+1) ≤ J ∨ (z (i+1) : Int)+digits b (l+i) ≤
        ↑(z i)+↑(digits b (z i))+(A+↑((b-1)*p)) := by
    have eq := seg (l+i) (by omega) (by omega)
    simp only [Chart.positive, Matched.drop, Nat.zero_add] at eq
    right
    unfold z
    rw [show l+(i+1) = l+i+1 by omega]
    omega
  have start : z 0 ≤ J := by unfold z; rw [Nat.add_zero]; omega
  have bound := linear J (hi-l) l z start steps (hi-l) (Nat.le_refl _)
  have enough : Q ≤ z (hi-l) := by unfold z; rw [Nat.add_sub_of_le hl']; omega
  exact Nat.le_trans (Nat.le_trans enough bound) (Nat.mul_le_mul_left C (by unfold J; omega))

/-- Quantitative continuity at the target. The same N works at every
clock of every portion above the specified order. -/
theorem near_deadline (hb : 3 ≤ b) (A : Int) (p : Nat) :
    ∃ N : Nat, ∀ {h lo hi τ w t : Nat} {x : Nat → Nat}, N ≤ h →
      PortionHit b A (b^h) lo hi x τ w → N*(hi-t) ≤ b^h →
      b^h - portionRecord (b^h) lo hi x t < b^(h-p) := by
  obtain ⟨C, cost⟩ := final_cell_cost hb A p
  let F := b^p*C
  obtain ⟨n, small⟩ := affine_pow (by omega : 2 ≤ b) (2*F*(b-1)) (2*F*A.toNat)
  refine ⟨p+n+2*F, ?_⟩
  intro h lo hi τ w t x hh hit time
  apply Nat.lt_of_not_ge
  intro far
  have hp : p ≤ h := by omega
  have raw := Nat.mul_le_mul_left (b^p) (cost hp hit far)
  rw [← Nat.pow_add, Nat.add_sub_of_le hp, ← Nat.mul_assoc] at raw
  have twice := Nat.mul_le_mul_left 2 raw
  rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc _ (b-1)] at twice
  have init := small h (by omega)
  have extra := Nat.le_trans (Nat.mul_le_mul_right (hi-t) (by omega : 2*F ≤ p+n+2*F)) time
  unfold F at *
  omega

end Classification.General.PortionHit
