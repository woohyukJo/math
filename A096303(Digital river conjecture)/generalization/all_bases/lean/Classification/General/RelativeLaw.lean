import Classification.General.MassRatioLimit

/-!
Obtain the mass law on arbitrary ordered level pairs by subtracting
parent-relative comparisons at their endpoints. The parent denominator Z,
the output mass Y and the actual relative masses F vary with the sample.
-/

namespace Classification.General.RelativeLaw

open Mass GridContinuity TerminatingLimit LevelPair

variable {Z Y X X' W W' : Nat → Nat}

/-- Natural subtraction is nonexpanding in the sum of the two endpoint
    errors. This does not require an order assumption on the approximants. -/
theorem subtract (x : Vanishing Z X X') (y : Vanishing Z W W') :
    Vanishing Z (fun k => X k-W k) (fun k => X' k-W' k) := by
  intro M
  apply ((x (2*M)).and (y (2*M))).imp
  rintro k ⟨hx, hy⟩
  have tri : Nat.dist (X k-W k) (X' k-W' k) ≤
      Nat.dist (X k) (X' k) + Nat.dist (W k) (W' k) := by
    unfold Nat.dist dist
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left M tri)
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at hx hy
  omega

theorem replace (h : Vanishing Z X W) (left : Eventually fun k => X k = X' k)
    (right : Eventually fun k => W k = W' k) : Vanishing Z X' W' := by
  intro M
  apply ((h M).and (left.and right)).imp
  rintro k ⟨le, l, r⟩
  rwa [← l, ← r]

/-- Relative comparison at a single interior level on its own clock grid. -/
def Points (b : Nat) (z : Weight) (d p : Nat → Nat → Nat)
    (Z Y : Nat → Nat) (F : Nat → Nat → Nat → Nat) :=
  ∀ n i, Interior b n i →
    Vanishing Z (fun k => (geom z b)^(d n i) * F n i k)
      (fun k => Y k * cumulative z b (d n i) (p n i))

/-- Actual output differences have the fixed spatial mass, in the
    original parent units. A separate cutoff is allowed at every H. -/
def Differences (b : Nat) (z : Weight) (Z : Nat → Nat) (F : Nat → Nat → Nat → Nat) :=
  ∀ n i m j, Interior b n i → Interior b m j → n ≤ m → lift b m n i < j →
    ∀ H ≥ m, Eventually fun k =>
      (geom z b)^H * (F m j k - F n i k) =
        Z k * (cumulative z b H (lift b H m j) - cumulative z b H (lift b H n i))

variable {b n i m j H C P Q : Nat} {z : Weight} {d p : Nat → Nat → Nat}
  {F : Nat → Nat → Nat → Nat}

theorem Points.on_grid (points : Points b z d p Z Y F) (hb : 2 ≤ b)
    (inv : Inverse b C d p) (hi : Interior b n i) (hd : d n i ≤ H) :
    Vanishing Z (fun k => (geom z b)^H * F n i k)
      (fun k => Y k * cumulative z b H (lift b H (d n i) (p n i))) := by
  apply replace (MassRatioLimit.scale_right (points n i hi) ((geom z b)^(H-d n i)))
  · refine ⟨0, fun k _ => ?_⟩
    change (geom z b)^(d n i) * F n i k * (geom z b)^(H-d n i) = _
    rw [Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_of_le hd]
  · refine ⟨0, fun k _ => ?_⟩
    change Y k * cumulative z b (d n i) (p n i) * (geom z b)^(H-d n i) = _
    rw [cumulative_lift hb z hd (inv.range n i hi), Nat.mul_assoc]

/-- Both approximations may have different original denominators. -/
theorem pair_at (hb : 2 ≤ b) (inv : Inverse b C d p)
    (points : Points b z d p Z Y F) (diff : Differences b z Z F)
    (hi : Interior b n i) (hj : Interior b m j) (nm : n ≤ m) (lt : lift b m n i < j)
    (hm : m ≤ H) (hd : d n i ≤ H) (he : d m j ≤ H) :
    MassRatioLimit.ApproxEq b z d p Z Y n i m j H := by
  refine ⟨Nat.le_trans nm hm, hm, hd, he, ?_⟩
  apply replace (subtract (points.on_grid hb inv hj he) (points.on_grid hb inv hi hd))
  · apply (diff n i m j hi hj nm lt H hm).imp
    intro k eq
    simp only [← Nat.mul_sub_left_distrib, eq, MassRatioLimit.deltaOut]
  · refine ⟨0, fun k _ => ?_⟩
    simp only [MassRatioLimit.deltaTime, Nat.mul_sub_left_distrib]

theorem adjacent (hb : 2 ≤ b) (inv : Inverse b C d p)
    (points : Points b z d p Z Y F) (diff : Differences b z Z F) :
    MassRatioLimit.ApproximateLaw b z d p Z Y := by
  intro n i m hi hn
  let j := next b n i m
  have hj : Interior b m j := next_interior hb hi hn
  refine ⟨max m (max (d n i) (d m j)), ?_⟩
  exact pair_at hb inv points diff hi hj (Nat.le_of_lt hn) (Nat.lt_succ_self _)
    (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- Once a limiting ratio is known, every common grid gives an exact
    mass equation for this pair. -/
theorem exact_at (hb : 2 ≤ b) (inv : Inverse b C d p)
    (positive : Eventually fun k => 0 < Z k)
    (points : Points b z d p Z Y F) (diff : Differences b z Z F)
    (ratio : Vanishing Z (fun k => P*Z k) (fun k => Q*Y k))
    (hi : Interior b n i) (hj : Interior b m j) (nm : n ≤ m) (lt : lift b m n i < j)
    (hm : m ≤ H) (hd : d n i ≤ H) (he : d m j ≤ H) :
    MassEq b z P Q d p n i m j H :=
  (pair_at hb inv points diff hi hj nm lt hm hd he).exact positive ratio

/-- The common slope is rational and positive. The two sampled masses
    need no upper ratio bound. -/
theorem proportional (hb : 2 ≤ b) (hz : z.Valid) (inv : Inverse b C d p)
    (positive : Eventually fun k => 0 < Z k)
    (points : Points b z d p Z Y F) (diff : Differences b z Z F) :
    ∃ P Q, 0 < P ∧ 0 < Q ∧ Proportional b z P Q d p ∧
      Vanishing Z (fun k => P * Z k) (fun k => Q * Y k) := by
  obtain ⟨P, Q, hp, hq, _, ratio⟩ :=
    MassRatioLimit.common_ratio hb hz positive (adjacent hb inv points diff)
  refine ⟨P, Q, hp, hq, ?_, ratio⟩
  intro n i m j hi hj nm lt
  refine ⟨max m (max (d n i) (d m j)), ?_⟩
  exact exact_at hb inv positive points diff ratio hi hj nm lt (by omega) (by omega) (by omega)

end Classification.General.RelativeLaw
