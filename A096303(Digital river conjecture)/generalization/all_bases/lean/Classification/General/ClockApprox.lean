import Classification.General.LevelCrossing
import Classification.General.TimingPortion
import Classification.General.TerminatingLimit

/-!
Sparse time approximants for the last passage of a level. On a subcell
with sufficiently many nonzero clock digits, the negative coefficient
bound limits the growth of the record. Two consecutive such subcells
cannot straddle a last passage under the stated growth hypothesis.
-/

namespace Classification.General.ClockApprox

open TerminatingLimit

/-- Last offset in [0,W) at which the sample is at most Y, with default
zero for an empty search. The bracketing hypotheses rule out the default. -/
def lastClock (f : Nat → Nat) (T W Y : Nat) : Nat :=
  match W with
  | 0 => 0
  | n+1 => if f (T+n) ≤ Y then n else lastClock f T n Y

structure Bracket (f : Nat → Nat) (T W Y t : Nat) : Prop where
  inside : t < W
  below : f (T+t) ≤ Y
  after : ∀ s : Nat, t < s → s ≤ W → Y < f (T+s)

variable {f : Nat → Nat} {T W Y t s : Nat}

/-- This construction does not require monotonicity. -/
theorem lastClock_spec (start : f T ≤ Y) (finish : Y < f (T+W)) :
    Bracket f T W Y (lastClock f T W Y) := by
  induction W with
  | zero => rw [Nat.add_zero] at finish; omega
  | succ W ih =>
    rw [lastClock]
    by_cases last : f (T+W) ≤ Y
    · rw [if_pos last]
      refine ⟨Nat.lt_succ_self W, last, ?_⟩
      intro s hs hs'
      rw [show s = W+1 by omega]
      exact finish
    · rw [if_neg last]
      have old := ih (Nat.lt_of_not_ge last)
      refine ⟨Nat.lt_succ_of_lt old.inside, old.below, ?_⟩
      intro s hs hs'
      by_cases top : s = W+1
      · rw [top]; exact finish
      exact old.after s hs (by omega)

theorem Bracket.next (h : Bracket f T W Y t) : Y < f (T+(t+1)) :=
  h.after _ (Nat.lt_succ_self _) h.inside

theorem Bracket.finish (h : Bracket f T W Y t) : Y < f (T+W) :=
  h.after _ h.inside (Nat.le_refl _)

theorem Bracket.unique (h : Bracket f T W Y t) (h' : Bracket f T W Y s) : t = s := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun lt =>
      Nat.not_le_of_gt (h'.after t lt (Nat.le_of_lt h.inside)) h.below
  · exact Nat.le_of_not_lt fun lt =>
      Nat.not_le_of_gt (h.after s lt (Nat.le_of_lt h'.inside)) h'.below

theorem Bracket.mono {Y' : Nat} (h : Bracket f T W Y t) (h' : Bracket f T W Y' s)
    (le : Y ≤ Y') : t ≤ s :=
  Nat.le_of_not_lt fun lt => Nat.not_le_of_gt (h'.after t lt (Nat.le_of_lt h.inside))
    (Nat.le_trans h.below le)

theorem Bracket.le_iff (h : Bracket f T W Y t)
    (mono : ∀ {i j}, i ≤ j → f i ≤ f j) (hs : s ≤ W) : f (T+s) ≤ Y ↔ s ≤ t := by
  constructor
  · exact fun le => Nat.le_of_not_lt fun ht => Nat.not_le_of_gt (h.after s ht hs) le
  · exact fun le => Nat.le_trans (mono (Nat.add_le_add_left le T)) h.below

theorem Bracket.eq_lastClock (h : Bracket f T W Y t)
    (mono : ∀ {i j}, i ≤ j → f i ≤ f j) : t = lastClock f T W Y := by
  have start := Nat.le_trans (mono (Nat.le_add_right T t)) h.below
  exact h.unique (lastClock_spec start h.finish)

/-- Growth required only on complete subcells strictly after the bracket.
F will be the uniform bound on fresh crossing heights. -/
def Growth (b i p d Y t C F : Nat) (f : Nat → Nat) : Prop :=
  ∀ j : Nat, j < b^d → t < j*b^(p-d) →
    f (i*b^p + j*b^(p-d)) ≤ Y + C*F →
    Y + C*C*F < f (i*b^p + (j+1)*b^(p-d))

variable {b m C G i p d H lo hi τ w F j u v : Nat}
  {A cut : Int} {x : Nat → Nat}

/-- An increment bound on all complete subcells is sufficient. In a cell
past the bracket the starting record already exceeds Y strictly. -/
theorem Growth.of_increments (hd : d ≤ p)
    (bracket : Bracket f (i*b^p) (b^p) Y t)
    (rise : ∀ j, j < b^d →
      C*C*F ≤ f (i*b^p+(j+1)*b^(p-d)) - f (i*b^p+j*b^(p-d))) :
    Growth b i p d Y t C F f := by
  intro j hj later _
  have limit : j*b^(p-d) ≤ b^p := by
    have h := Nat.mul_le_mul_right (b^(p-d)) (Nat.le_of_lt hj)
    rwa [← Nat.pow_add, Nat.add_sub_of_le hd] at h
  have here := bracket.after _ later limit
  have move := rise j hj
  by_cases pos : 0 < C*C*F
  · omega
  · -- For a zero floor, use the strict bracket at the right endpoint.
    have upper : (j+1)*b^(p-d) ≤ b^p := by
      have h := Nat.mul_le_mul_right (b^(p-d)) (show j+1 ≤ b^d from hj)
      rwa [← Nat.pow_add, Nat.add_sub_of_le hd] at h
    have next : Y < f (i*b^p+(j+1)*b^(p-d)) := bracket.after _ (Nat.lt_of_lt_of_le later
      (Nat.mul_le_mul_right (b^(p-d)) (Nat.le_succ j))) upper
    omega

/-- A record bracket always comes from an actual step of the path.
Constant extensions and clipping cannot create a spurious crossing. -/
theorem record_bracket (hb : 2 ≤ b) (hit : PortionHit b A (b^H) lo hi x τ w)
    (bracket : Bracket (portionRecord (b^H) lo hi x) T W Y t) :
    lo ≤ T+t ∧ T+t < hi ∧ x (T+t) ≤ Y ∧ Y < x (T+t+1) ∧
      x (T+t+1) ≤ Y + crossingFloor b H A := by
  have before := bracket.below
  have after := bracket.next
  rw [← Nat.add_assoc] at after
  obtain ⟨l, r, hl, hlr, hr, hl', hr', low, high, seg, hsmall⟩ :=
    hit.record_segment (Nat.lt_of_le_of_lt before after)
  have step := seg.growth hb (Nat.le_refl _) hlr (hsmall _ (Nat.le_refl _) hlr)
  have eq : l = T+t := by omega
  have eq' : r = T+t+1 := by omega
  subst l r
  unfold crossingFloor
  omega

/-- The upper comparison for a negative coefficient transfers to the
clipped running maximum, including any constant extensions. -/
theorem record_negative (L : LevelBounds b m cut C G)
    (hit : PortionHit b A (b^H) lo hi x τ w)
    (left : i*b^p ≤ u) (right : v ≤ (i+1)*b^p)
    (cheap : cellCoefficient b i Y A ≤ cut) (floor : crossingFloor b H A ≤ F)
    (start : portionRecord (b^H) lo hi x u ≤ Y+F) :
    portionRecord (b^H) lo hi x v ≤ Y+C*F := by
  by_cases rise : portionRecord (b^H) lo hi x u < portionRecord (b^H) lo hi x v
  · obtain ⟨l, r, hl, hlr, hr, _, _, low, high, exactSteps, size⟩ := hit.record_segment rise
    have seg : CellSegment b i p H l r A x := by
      refine ⟨Nat.le_of_lt hlr, Nat.le_trans left hl, Nat.le_trans hr right, size, ?_⟩
      intro a ha ha'
      have eq := exactSteps a ha ha'
      unfold Chart.positive at eq
      omega
    exact Nat.le_trans high (L.negative seg floor (Nat.le_trans low start) cheap)
  · have := Nat.le_mul_of_pos_left F L.positive
    omega

private theorem subcell_negative (L : LevelBounds b m cut C G)
    (hit : PortionHit b A (b^H) lo hi x τ w) (hd : d ≤ p) (hj : j < b^d)
    (left : j*b^(p-d) ≤ u) (right : v ≤ (j+1)*b^(p-d))
    (cheap : cellCoefficient b i Y A - ↑(digits b j) ≤ cut)
    (floor : crossingFloor b H A ≤ F)
    (start : portionRecord (b^H) lo hi x (i*b^p + u) ≤ Y+F) :
    portionRecord (b^H) lo hi x (i*b^p + v) ≤ Y+C*F := by
  have hb : 2 ≤ b := Nat.le_trans (by decide) L.base
  have split (q : Nat) : (i*b^d + q)*b^(p-d) = i*b^p + q*b^(p-d) := by
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hd]
  apply record_negative (i := i*b^d+j) (p := p-d) L hit _ _ _ floor start
  · rw [split]
    exact Nat.add_le_add_left left _
  · rw [Nat.add_assoc (i*b^d), split]
    exact Nat.add_le_add_left right _
  · unfold cellCoefficient at cheap ⊢
    rw [digits_prefix hb i d j hj]
    omega

/-- At least one of the two nearest mesh endpoints has bounded digit sum.
If the containing cell is last, its right endpoint has digit sum one. -/
theorem sparse_clock (L : LevelBounds b m cut C G)
    (hit : PortionHit b A (b^H) lo hi x τ w) (hd : d ≤ p)
    (bracket : Bracket (portionRecord (b^H) lo hi x) (i*b^p) (b^p) Y t)
    (grow : Growth b i p d Y t C (crossingFloor b H A) (portionRecord (b^H) lo hi x)) :
    ∃ j, Sparse b d (max 1 (cellCoefficient b i Y A - cut).toNat) j ∧
      dist t (j*b^(p-d)) ≤ b^(p-d) := by
  have hb : 2 ≤ b := Nat.le_trans (by decide) L.base
  let K := max 1 (cellCoefficient b i Y A - cut).toNat
  let F := crossingFloor b H A
  let W := b^(p-d)
  let j := t / W
  have hW : 0 < W := Nat.pow_pos (by omega)
  have hj : j < b^d := by
    apply (Nat.div_lt_iff_lt_mul hW).mpr
    unfold W
    rw [← Nat.pow_add, Nat.add_sub_of_le hd]
    exact bracket.inside
  have left : j*W ≤ t := Nat.div_mul_le_self _ _
  have right : t < (j+1)*W := (Nat.div_lt_iff_lt_mul hW).mp (Nat.lt_succ_self _)
  have closeL : dist t (j*W) ≤ W := by
    rw [Nat.succ_mul] at right
    unfold dist
    omega
  have closeR : dist t ((j+1)*W) ≤ W := by
    unfold dist
    rw [Nat.succ_mul] at right ⊢
    omega
  by_cases small : digits b j ≤ K
  · exact ⟨j, ⟨Nat.le_of_lt hj, small⟩, closeL⟩
  refine ⟨j+1, ⟨hj, ?_⟩, closeR⟩
  by_cases last : j+1 = b^d
  · have hone : digits b (b^d) = 1 := by
      simpa [digits_small hb 1 hb] using digits_shift hb 1 d
    rw [last, hone]
    exact Nat.le_max_left _ _
  have hj' : j+1 < b^d := by omega
  have cheap : cellCoefficient b i Y A - ↑(digits b j) ≤ cut := by unfold K at small; omega
  have mid := subcell_negative L hit hd hj left (Nat.le_refl _) cheap (Nat.le_refl _)
    (Nat.le_trans bracket.below (Nat.le_add_right _ _))
  have high := grow (j+1) hj' right mid
  apply Nat.le_of_not_lt
  intro expensive
  have cheap' : cellCoefficient b i Y A - ↑(digits b (j+1)) ≤ cut := by omega
  have bound := subcell_negative L hit hd hj' (Nat.le_refl _) (Nat.le_refl _) cheap'
    (Nat.le_mul_of_pos_left F L.positive) mid
  rw [Nat.mul_assoc C C] at high
  exact Nat.not_le_of_gt high bound

/-- Apply the finite estimate along any sequence with eventually bounded
coefficient difference. The witnesses may depend on the requested mesh.
The local clock and the depth sequence are fixed throughout. -/
theorem approx (L : LevelBounds b m cut C G) {K : Nat} {depth clock : Nat → Nat}
    (deep : Deep depth)
    (samples : ∀ d : Nat, Eventually fun n =>
      ∃ (i H lo hi τ w Y : Nat) (A : Int) (x : Nat → Nat),
        PortionHit b A (b^H) lo hi x τ w ∧
        Bracket (portionRecord (b^H) lo hi x) (i*b^(depth n)) (b^(depth n)) Y (clock n) ∧
        max 1 (cellCoefficient b i Y A - cut).toNat ≤ K ∧
        Growth b i (depth n) d Y (clock n) C (crossingFloor b H A)
          (portionRecord (b^H) lo hi x)) :
    Approx b K 1 depth clock := by
  intro d
  apply ((deep d).and (samples d)).imp
  rintro n ⟨hd, i, H, lo, hi, τ, w, Y, A, x, hit, bracket, bound, grow⟩
  obtain ⟨j, ⟨hj, hj'⟩, near⟩ := sparse_clock L hit hd bracket grow
  exact ⟨j, ⟨hj, Nat.le_trans hj' bound⟩, by rw [Nat.one_mul]; exact near⟩

end Classification.General.ClockApprox
