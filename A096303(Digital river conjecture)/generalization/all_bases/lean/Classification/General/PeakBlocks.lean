import Classification.General.PeakUpper

/-! Concatenate the clipped four-digit words at every later time
prefix. A state prefix may also be removed, provided its digit cost
is paid for by the clock prefix. -/
namespace Classification.General.PeakWord

open Matched

variable {b lo hi T Y : Nat} {a c p : Int} {x : Nat → Nat} {allow : Int → Prop}

theorem Checked.aligned (check : Checked b a allow) (hb : 11 ≤ b) (ha : a ≤ 1)
    (rot : Rotates (b^4) allow) (align : b^4 ∣ T) (pay : coefficient b c T Y ≤ a)
    (left : T ≤ lo) (le : lo ≤ hi) (right : hi ≤ T+b^4)
    (seg : ExactPortion b c lo hi x) (ok : allow p) (phase : PortionPhase b c lo hi x p)
    (prefixY : b^6 ∣ Y)
    (above : ∀ t, lo ≤ t → t ≤ hi → Y ≤ x t)
    (below : ∀ t, lo ≤ t → t < hi → x t < Y+b^6)
    (init : x lo ≤ Y+floor b a ∨ (lo = T ∧ x lo ≤ Y+start b a)) :
    x hi < Y+(b^5+2*(b-1)) ∧ (hi = T+b^4 → x hi ≤ Y+start b a) := by
  have hb2 : 2 ≤ b := by omega
  have sub := seg.shift_prefixes hb2 align prefixY left right above below
  have norm := normal_drop hb2 left (above lo (Nat.le_refl _) le) (phase lo (Nat.le_refl _) le)
  obtain ⟨y, word⟩ := check _ (rot T align p ok)
  have input : drop T Y x (lo-T) ≤ floor b a ∨
      (lo-T = 0 ∧ drop T Y x (lo-T) ≤ start b a) := by
    rw [drop_eval _ _ left]
    omega
  obtain ⟨small, last⟩ := word.lower hb ha pay (by omega) (by omega) sub (sub.phase hb2 norm) input
  rw [drop_eval _ _ (by omega : T ≤ hi)] at small last
  exact ⟨by omega, fun he => by have := last (by omega); omega⟩

/-- The first block may start partway through its word at height H.
At subsequent boundaries the return estimate supplies the weaker
starting allowance V. The final block may stop at an arbitrary clock. -/
theorem Checked.across (check : Checked b a allow) (hb : 11 ≤ b) (ha : a ≤ 1)
    (rot : Rotates (b^4) allow)
    (pay : ∀ T, b^4 ∣ T → lo < T+b^4 → T < hi → coefficient b c T Y ≤ a)
    (le : lo ≤ hi) (seg : ExactPortion b c lo hi x) (ok : allow p)
    (phase : PortionPhase b c lo hi x p) (prefixY : b^6 ∣ Y)
    (above : ∀ t, lo ≤ t → t ≤ hi → Y ≤ x t)
    (below : ∀ t, lo ≤ t → t < hi → x t < Y+b^6) (init : x lo ≤ Y+floor b a) :
    x hi < Y+(b^5+2*(b-1)) := by
  have room := start_room hb ha
  have first : x lo ≤ Y+start b a := by unfold start; omega
  have hM : 0 < b^4 := Nat.pow_pos (by omega)
  have blocks (q : Nat) :
      ∀ t, lo ≤ t → t ≤ hi → t ≤ q*b^4 →
        x t < Y+(b^5+2*(b-1)) ∧ (t = q*b^4 → x t ≤ Y+start b a) := by
    induction q with
    | zero =>
      intro t ht _ hend
      rw [Nat.zero_mul] at hend
      rw [show t = lo by omega]
      exact ⟨by omega, fun _ => first⟩
    | succ q ih =>
      intro t ht ht' hend
      rw [Nat.succ_mul q (b^4)] at hend ⊢
      let T := q*b^4
      by_cases early : t ≤ T
      · exact ⟨(ih _ ht ht' early).1, fun _ => by unfold T at early; omega⟩
      by_cases begin : t = lo
      · rw [begin]
        exact ⟨by omega, fun _ => first⟩
      let s := max lo T
      have hl : lo ≤ s := Nat.le_max_left _ _
      have hT : T ≤ s := Nat.le_max_right _ _
      have hs : s ≤ t := by unfold s; omega
      have align : b^4 ∣ T := Nat.dvd_mul_left _ _
      have cost := pay T align (by unfold T; omega) (by omega)
      have entry : x s ≤ Y+floor b a ∨ (s = T ∧ x s ≤ Y+start b a) := by
        by_cases old : T ≤ lo
        · rw [show s = lo from Nat.max_eq_left old]
          exact .inl init
        have e : s = T := Nat.max_eq_right (by omega)
        rw [e]
        exact .inr ⟨rfl, (ih T (by omega) (by omega) (Nat.le_refl _)).2 rfl⟩
      exact check.aligned hb ha rot align cost hT hs hend (seg.restrict hl ht') ok
        (phase.restrict hl ht') prefixY
        (fun i h h' => above i (by omega) (by omega))
        (fun i h h' => below i (by omega) (by omega)) entry
  exact (blocks hi hi le (Nat.le_refl _) (Nat.le_mul_of_pos_right _ hM)).1

/-- Arbitrary entry clock, arbitrary duration, and every lower
coefficient. The height bound is independent of both clocks. -/
theorem Checked.word_peak (check : Checked b a allow) (hb : 11 ≤ b) (ha : a ≤ 1)
    (rot : Rotates (b^4) allow) (hc : c ≤ a) (le : lo ≤ hi)
    (seg : ExactPortion b c lo hi x) (ok : allow p) (phase : PortionPhase b c lo hi x p)
    (init : x lo ≤ floor b a) : x hi < b^5+2*(b-1) := by
  have all (t : Nat) (ht : lo ≤ t) (ht' : t ≤ hi) : x t < b^5+2*(b-1) := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      have pay (T : Nat) (_ : b^4 ∣ T) (_ : lo < T+b^4) (_ : T < t) :
          coefficient b c T 0 ≤ a := by rw [coefficient, digits_zero]; omega
      have below (i : Nat) (hl : lo ≤ i) (hu : i < t) : x i < 0+b^6 := by
        have := ih i hu hl (by omega)
        have := upper_room hb
        omega
      have h := check.across hb ha rot pay ht (seg.restrict (Nat.le_refl _) ht') ok
        (phase.restrict (Nat.le_refl _) ht') (Nat.dvd_zero _)
        (fun _ _ _ => Nat.zero_le _) below (by simpa using init)
      simpa using h
  exact all hi le (Nat.le_refl _)

end Classification.General.PeakWord
