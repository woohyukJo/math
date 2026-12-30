import Classification.General.Projection

/-! Running records of a finite exact first passage. Extend by the
initial value on the left and by the clipped target on the right.
A strict increase between samples has an exact witness between their
two clocks, even when an endpoint is in a constant extension. -/
namespace Classification.General

def portionRecord (P lo hi : Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => min P (x lo)
  | t+1 => max (portionRecord P lo hi x t) (min P (x (min hi (max lo (t+1)))))

def portionSample (b k lo hi : Nat) (x : Nat → Nat) (s : Nat) : Nat :=
  portionRecord (b^(8+k)) lo hi x (s*b^k)

namespace PortionHit

variable {b P lo hi τ w u v t k : Nat} {A : Int} {x : Nat → Nat}
    (hit : PortionHit b A P lo hi x τ w)

include hit

theorem record_zero : portionRecord P lo hi x 0 = x lo := by
  rw [portionRecord, Nat.min_eq_right (Nat.le_of_lt (hit.below lo (Nat.le_refl _) hit.nonempty))]

theorem record_start (ht : t ≤ lo) : portionRecord P lo hi x t = x lo := by
  have small := hit.below lo (Nat.le_refl _) hit.nonempty
  induction t with
  | zero => exact hit.record_zero
  | succ t ih =>
    rw [portionRecord, ih (by omega), Nat.max_eq_left ht, Nat.min_eq_right (Nat.le_of_lt hit.nonempty),
        Nat.min_eq_right (Nat.le_of_lt small), Nat.max_self]

theorem record_attained (t : Nat) :
    ∃ r, lo ≤ r ∧ r ≤ hi ∧ r ≤ max lo t ∧ portionRecord P lo hi x t = min P (x r) := by
  induction t with
  | zero => exact ⟨lo, Nat.le_refl _, Nat.le_of_lt hit.nonempty, Nat.le_max_left _ _, rfl⟩
  | succ t ih =>
    obtain ⟨r, hl, hr, hm, he⟩ := ih
    have := hit.nonempty
    rw [portionRecord, he]
    by_cases big : min P (x r) ≤ min P (x (min hi (max lo (t+1))))
    · exact ⟨min hi (max lo (t+1)), by omega, by omega, by omega, Nat.max_eq_right big⟩
    exact ⟨r, hl, hr, by omega, Nat.max_eq_left (by omega)⟩

theorem record_bound (t : Nat) : portionRecord P lo hi x t ≤ P := by
  obtain ⟨_, _, _, _, he⟩ := hit.record_attained t
  rw [he]
  exact Nat.min_le_left _ _

theorem record_end (ht : hi ≤ t) : portionRecord P lo hi x t = P := by
  have := hit.nonempty
  have bounded := hit.record_bound t
  cases t with
  | zero => omega
  | succ t =>
    apply Nat.le_antisymm bounded
    rw [portionRecord, Nat.max_eq_right (by omega : lo ≤ t+1),
        Nat.min_eq_left ht, hit.hit, Nat.min_eq_left (by omega : P ≤ P+w)]
    exact Nat.le_max_right _ _

theorem record_mono (h : u ≤ v) : portionRecord P lo hi x u ≤ portionRecord P lo hi x v := by
  by_cases done : hi ≤ v
  · rw [hit.record_end done]
    exact hit.record_bound _
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  clear h done
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [Nat.add_succ, portionRecord]
    exact Nat.le_trans ih (Nat.le_max_left _ _)

theorem record_majorizes (left : lo ≤ t) (right : t < hi) :
    x t ≤ portionRecord P lo hi x t := by
  have small := hit.below _ left right
  cases t with
  | zero =>
    rw [hit.record_zero, show lo = 0 by omega]
    exact Nat.le_refl _
  | succ t =>
    rw [portionRecord, Nat.max_eq_right left, Nat.min_eq_right (Nat.le_of_lt right),
        Nat.min_eq_right (Nat.le_of_lt small)]
    exact Nat.le_max_right _ _

/-- Only the first and last heights of the witness are compared with
the records. In between it follows the exact recurrence, with every
input strictly below P. -/
theorem record_segment (rise : portionRecord P lo hi x u < portionRecord P lo hi x v) :
    ∃ l r, u ≤ l ∧ l < r ∧ r ≤ v ∧ lo ≤ l ∧ r ≤ hi ∧
      x l ≤ portionRecord P lo hi x u ∧ portionRecord P lo hi x v ≤ x r ∧
      ExactPortion b A l r x ∧ ∀ t, l ≤ t → t < r → x t < P := by
  obtain ⟨r, hr, hr', hrv, val⟩ := hit.record_attained v
  have top := hit.record_bound v
  have inside : u < hi := by
    by_cases e : hi ≤ u
    · rw [hit.record_end e] at rise
      omega
    omega
  have init := hit.record_mono (Nat.zero_le u)
  rw [hit.record_zero] at init
  have later : u < r := by
    by_cases e : r ≤ u
    · have := Nat.le_trans (hit.record_majorizes hr (by omega)) (hit.record_mono e)
      omega
    omega
  have after : lo < r := by
    by_cases e : lo = r
    · rw [← e] at val
      omega
    omega
  have low : x (max lo u) ≤ portionRecord P lo hi x u := by
    by_cases e : u ≤ lo
    · rwa [Nat.max_eq_left e]
    rw [Nat.max_eq_right (by omega : lo ≤ u)]
    exact hit.record_majorizes (by omega) inside
  refine ⟨max lo u, r, by omega, by omega, by omega, by omega, hr', low, by omega,
    hit.portion.restrict (by omega) hr', ?_⟩
  exact fun t hl hh => hit.below _ (by omega) (by omega)

omit hit

theorem sample_segment (first : PortionHit b A (b^(8+k)) lo hi x τ w)
    (rise : portionSample b k lo hi x u < portionSample b k lo hi x v) :
    ∃ l r, u*b^k ≤ l ∧ l < r ∧ r ≤ v*b^k ∧ lo ≤ l ∧ r ≤ hi ∧
      x l ≤ portionSample b k lo hi x u ∧ portionSample b k lo hi x v ≤ x r ∧
      ExactPortion b A l r x ∧ ∀ t, l ≤ t → t < r → x t < b^(8+k) :=
  first.record_segment rise

end PortionHit
end Classification.General
