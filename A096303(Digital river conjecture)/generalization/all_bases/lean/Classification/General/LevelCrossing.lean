import Classification.General.NegativeFloor
import Classification.General.CoefficientGrowth

/-!
Finite last passage in an aligned time cell, as in BernoulliLines §§2–3.
The spatial level can be arbitrary. Inputs have a digit bound, while a
crossing output is allowed to exceed the bound.
-/

namespace Classification.General

open Mass

private theorem digits_add_units {b : Nat} (hb : 2 ≤ b) (m n : Nat) :
    digits b (m+n) ≤ digits b m + n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := Reverse.digits_add_power hb 0 (m+n)
    rw [Nat.pow_zero, Nat.add_comm 1, Nat.add_assoc] at h
    omega

/-- Subadditivity with no condition on the relative sizes of the summands
or on the number of carries. -/
theorem digits_add_le (b m n : Nat) : digits b (m+n) ≤ digits b m + digits b n := by
  by_cases hb : 2 ≤ b
  · induction n using Nat.strongRecOn generalizing m with
    | ind n ih =>
      by_cases hz : n = 0
      · rw [hz, Nat.add_zero]
        exact Nat.le_add_right _ _
      have hs := ih (n/b) (Nat.div_lt_self (by omega) hb) (m/b)
      have h1 := Nat.div_add_mod m b
      have h2 := Nat.div_add_mod n b
      have split : m+n = b*(m/b+n/b) + m%b + n%b := by rw [Nat.mul_add]; omega
      have h := digits_add_units hb (b*(m/b+n/b) + m%b) (n%b)
      rw [← split, digits_digit hb _ _ (Nat.mod_lt m (by omega : 0 < b))] at h
      rw [digits_eq hb m, digits_eq hb n]
      omega
  · rw [digits, dif_neg (by omega)]
    exact Nat.zero_le _

/-- The time clock starts at lo inside [i*b^p,(i+1)*b^p). The endpoint
hi can equal the right endpoint, because the last input is at hi-1. -/
structure CellSegment (b i p H lo hi : Nat) (A : Int) (x : Nat → Nat) : Prop where
  ordered : lo ≤ hi
  left : i*b^p ≤ lo
  right : hi ≤ (i+1)*b^p
  inputs : ∀ t, lo ≤ t → t < hi → x t < b^H
  step : ∀ t, lo ≤ t → t < hi →
    (x (t+1) : Int) + ↑(digits b t) ≤ ↑(x t) + ↑(digits b (x t)) + A

def crossingFloor (b H : Nat) (A : Int) := (b-1)*H + A.toNat

def cellCoefficient (b i Y : Nat) (A : Int) : Int := A + ↑(digits b Y) - ↑(digits b i)

variable {b i p H lo hi Y F v t m : Nat} {A : Int} {x : Nat → Nat}

/-- Translation of an individual upper comparison, including fresh entries.
The small floor pays for a jump across Y from below. -/
theorem translate_comparison_step {u v R : Nat} (hb : 2 ≤ b)
    (step : ComparisonStep b R A (i*b^p+t) u v) (ht : t < b^p)
    (small : u < b^H) (restart : R ≤ Y+F) (floor : crossingFloor b H A ≤ F) :
    ComparisonStep b F (cellCoefficient b i Y A) t (u-Y) (v-Y) := by
  by_cases low : v-Y ≤ F
  · exact .inl low
  rcases step with fresh | ⟨s, hs, move⟩
  · omega
  by_cases below : s < Y
  · have cap := digits_power_bound hb (Nat.lt_of_le_of_lt hs small)
    unfold crossingFloor at floor
    omega
  have sub := digits_add_le b Y (s-Y)
  rw [Nat.add_sub_of_le (by omega : Y ≤ s)] at sub
  rw [digits_prefix hb i p t ht] at move
  refine .inr ⟨s-Y, by omega, ?_⟩
  unfold cellCoefficient
  omega

theorem CellSegment.restrict (s : CellSegment b i p H lo hi A x)
    {u w : Nat} (hu : lo ≤ u) (huw : u ≤ w) (hw : w ≤ hi) :
    CellSegment b i p H u w A x :=
  ⟨huw, Nat.le_trans s.left hu, Nat.le_trans hw s.right,
    fun t hl hr => s.inputs t (Nat.le_trans hu hl) (Nat.lt_of_lt_of_le hr hw),
    fun t hl hr => s.step t (Nat.le_trans hu hl) (Nat.lt_of_lt_of_le hr hw)⟩

theorem CellSegment.span (s : CellSegment b i p H lo hi A x) : hi-lo ≤ b^p := by
  have l := s.left
  have r := s.right
  rw [Nat.succ_mul] at r
  omega

/-- After removing the time prefix, the excess is an unrestricted comparison
at the local coefficient, with a restart allowance at every crossing. -/
theorem CellSegment.translated (s : CellSegment b i p H lo hi A x) (hb : 2 ≤ b)
    (Y : Nat) (floor : crossingFloor b H A ≤ F) :
    ∀ t, t < hi-lo → ComparisonStep b F (cellCoefficient b i Y A)
      (lo - i*b^p + t) (x (lo+t)-Y) (x (lo+(t+1))-Y) := by
  intro t ht
  have left := s.left
  have right := s.right
  rw [Nat.succ_mul] at right
  have hl : lo ≤ lo+t := Nat.le_add_right _ _
  have hr : lo+t < hi := by omega
  have orig : ComparisonStep b 0 A (i*b^p + (lo-i*b^p+t)) (x (lo+t)) (x (lo+(t+1))) := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le left, ← Nat.add_assoc]
    exact .inr ⟨_, Nat.le_refl _, s.step _ hl hr⟩
  exact translate_comparison_step hb orig (by omega) (s.inputs _ hl hr) (Nat.zero_le _) floor

/-- The last step from at or below the pivot lands at a small excess.
All later positions, including the final one, lie strictly above Y. -/
theorem CellSegment.last_crossing (s : CellSegment b i p H lo hi A x) (hb : 2 ≤ b)
    (start : x lo ≤ Y) (hit : Y < x hi) :
    ∃ u : Nat, lo ≤ u ∧ u < hi ∧ x u ≤ Y ∧ x (u+1) ≤ Y + crossingFloor b H A ∧
      ∀ t, u < t → t ≤ hi → Y < x t := by
  have aux (n : Nat) (hl : lo ≤ n) (hend : Y < x n) :
      ∃ u, lo ≤ u ∧ u < n ∧ x u ≤ Y ∧ ∀ t, u < t → t ≤ n → Y < x t := by
    induction n with
    | zero =>
      rw [show lo = 0 by omega] at start
      omega
    | succ n ih =>
      have hle : lo ≤ n := by
        by_cases h : lo = n+1
        · rw [h] at start
          omega
        omega
      by_cases prev : x n ≤ Y
      · exact ⟨n, hle, Nat.lt_succ_self _, prev, fun t h h' =>
          by rw [show t = n+1 by omega]; exact hend⟩
      obtain ⟨u, h1, h2, h3, past⟩ := ih hle (by omega)
      refine ⟨u, h1, by omega, h3, ?_⟩
      intro t hut htn
      by_cases top : t = n+1
      · rw [top]; exact hend
      exact past t hut (by omega)
  obtain ⟨u, hl, hr, hlow, after⟩ := aux hi s.ordered hit
  refine ⟨u, hl, hr, hlow, ?_, after⟩
  have hd := digits_power_bound hb (s.inputs u hl hr)
  have h := s.step u hl hr
  unfold crossingFloor
  omega

/-- The constants are uniform in the coefficient A, the two cell locations,
the digit bounds and the path. The grouping length m controls the loss
for large positive local coefficients. -/
structure LevelBounds (b m : Nat) (cut : Int) (C G : Nat) : Prop where
  base : 3 ≤ b
  nonpositive : cut ≤ 0
  positive : 0 < C
  negative : ∀ {i p H lo hi Y F : Nat} {A : Int} {x : Nat → Nat},
    CellSegment b i p H lo hi A x → crossingFloor b H A ≤ F → x lo ≤ Y+F →
    cellCoefficient b i Y A ≤ cut → x hi ≤ Y + C*F
  growth : ∀ {i p H lo hi Y F : Nat} {A : Int} {x : Nat → Nat},
    CellSegment b i p H lo hi A x → crossingFloor b H A ≤ F → x lo ≤ Y+F →
    x hi ≤ Y + G * b^((cellCoefficient b i Y A).toNat/m) * (F + (hi-lo))

/-- Both finite restrictions on a translated segment follow from the
unit-stride comparison theorems. -/
theorem level_bounds (hb : 3 ≤ b) (hm : 0 < m) :
    ∃ (cut : Int) (C G : Nat), LevelBounds b m cut C G := by
  have hb2 : 2 ≤ b := by omega
  obtain ⟨cut, C, hcut, hC, negative⟩ := negative_floor hb
  obtain ⟨G, grow⟩ := coefficient_growth hb hm
  refine ⟨cut, C, G, hb, hcut, hC, ?_, ?_⟩
  · intro i p H lo hi Y F A x s floor start cheap
    let u := fun t => x (lo+t) - Y
    have init : u 0 ≤ F := by unfold u; rw [Nat.add_zero]; omega
    have h := negative _ cheap F (hi-lo) (lo-i*b^p) u init
      (s.translated hb2 Y floor) _ (Nat.le_refl _)
    unfold u at h
    rw [Nat.add_sub_of_le s.ordered] at h
    omega
  · intro i p H lo hi Y F A x s floor start
    let u := fun t => x (lo+t) - Y
    have init : u 0 ≤ F := by unfold u; rw [Nat.add_zero]; omega
    have h := grow (cellCoefficient b i Y A) F (hi-lo) (lo-i*b^p) _ u
      (UnitClocks.forward _ _) init (s.translated hb2 Y floor) _ (Nat.le_refl _)
    unfold u at h
    rw [Nat.add_sub_of_le s.ordered] at h
    omega

variable {cut : Int} {C G M : Nat}

/-- A sufficiently high passage from at or below Y forces the effective
coefficient strictly above the negative cutoff. -/
theorem LevelBounds.necessary (L : LevelBounds b m cut C G)
    (s : CellSegment b i p H lo hi A x) (start : x lo ≤ Y)
    (high : Y + C * crossingFloor b H A < x hi) :
    cut < cellCoefficient b i Y A := by
  apply Int.lt_of_not_ge
  intro low
  exact Nat.not_le_of_gt high (L.negative s (Nat.le_refl _) (by omega) low)

/-- Any later record achieved inside the cell satisfies both bounds.
The initial excess v is independent of the threshold for new crossings. -/
theorem LevelBounds.record (L : LevelBounds b m cut C G)
    (s : CellSegment b i p H lo hi A x) (start : x lo ≤ Y + v)
    (attained : ∃ t : Nat, lo ≤ t ∧ t ≤ hi ∧ x t = M) :
    let F := max v (crossingFloor b H A)
    M ≤ Y + G * b^((cellCoefficient b i Y A).toNat/m) * (F + (hi-lo)) ∧
      (Y + C*F < M → cut < cellCoefficient b i Y A) := by
  let F := max v (crossingFloor b H A)
  have floor : crossingFloor b H A ≤ F := Nat.le_max_right _ _
  have small : x lo ≤ Y + F := Nat.le_trans start
    (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  obtain ⟨t, ht, ht', rfl⟩ := attained
  have sub := s.restrict (Nat.le_refl lo) ht ht'
  constructor
  · have h := L.growth sub floor small
    exact Nat.le_trans h (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.sub_le_sub_right ht' lo) F)) Y)
  · intro high
    exact Int.lt_of_not_ge (fun low => Nat.not_le_of_gt high (L.negative sub floor small low))

/-- Quantitative delay after re-entering the upper part of a cell.
The rise cannot have occurred within N steps of an input at or below Y. -/
theorem LevelBounds.delay (L : LevelBounds b m cut C G)
    (s : CellSegment b i p H lo hi A x) {N : Nat} (start : x lo ≤ Y)
    (high : Y + G * b^((cellCoefficient b i Y A).toNat/m) *
      (crossingFloor b H A + N) < x hi) : N < hi-lo := by
  apply Nat.lt_of_not_ge
  intro short
  have h := L.growth (Y := Y) s (Nat.le_refl _) (by omega)
  exact Nat.not_le_of_gt high (Nat.le_trans h (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left short _)) _))

/-- Aligned spatial cell, the finite version of the positive-coefficient
estimate in BernoulliLines (6), with the grouped growth factor. -/
theorem LevelBounds.overlap (L : LevelBounds b m cut C G)
    (s : CellSegment b i p H lo hi A x) {j : Nat} (start : x lo ≤ (j+1)*b^p)
    (floor : crossingFloor b H A ≤ b^p) (attained : ∃ t, lo ≤ t ∧ t ≤ hi ∧ x t = M) :
    M ≤ j*b^p + G * b^((A + ↑(digits b j) - ↑(digits b i)).toNat/m) * (2*b^p) := by
  have hb := L.base
  rw [Nat.succ_mul] at start
  have h := (L.record s start attained).1
  rw [Nat.max_eq_left floor, cellCoefficient, digits_shift (by omega : 2 ≤ b)] at h
  have := s.span
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

/-- Interior point of an aligned spatial cell. Its extra digit cost is
exactly the digit sum of the low field, as in BernoulliLines (7). -/
theorem LevelBounds.interior (L : LevelBounds b m cut C G)
    (s : CellSegment b i p H lo hi A x) {j w : Nat} (hw : w < b^p)
    (start : x lo ≤ j*b^p+w) (attained : ∃ t, lo ≤ t ∧ t ≤ hi ∧ x t = M)
    (high : j*b^p+w + C * crossingFloor b H A < M) :
    cut < A + ↑(digits b j) - ↑(digits b i) + ↑(digits b w) := by
  obtain ⟨t, ht, ht', rfl⟩ := attained
  have h := L.necessary (s.restrict (Nat.le_refl _) ht ht') start high
  have hb := L.base
  rw [cellCoefficient, digits_prefix (by omega : 2 ≤ b) _ _ _ hw] at h
  omega

/-- Specialization with no grouping parameter and no restriction on Y. -/
theorem crossing_forces_coefficient (hb : 3 ≤ b) :
    ∃ (cut : Int) (C : Nat), cut ≤ 0 ∧ 0 < C ∧
      ∀ {i p H lo hi Y : Nat} {A : Int} {x : Nat → Nat},
        CellSegment b i p H lo hi A x → x lo ≤ Y →
        Y + C*((b-1)*H+A.toNat) < x hi → cut < A + ↑(digits b Y) - ↑(digits b i) := by
  obtain ⟨cut, C, _, L⟩ := level_bounds hb (by decide : 0 < 1)
  exact ⟨cut, C, L.nonpositive, L.positive, fun s start high => L.necessary s start high⟩

end Classification.General
