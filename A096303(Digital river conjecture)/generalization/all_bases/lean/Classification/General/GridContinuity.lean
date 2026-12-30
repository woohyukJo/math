import Classification.General.CellPrice
import Classification.General.TerminatingLimit

/-!
Uniform continuity of the cumulative digit mass and of its inverse on
integer grids. Every modulus is independent of the finest depth H.
-/

/-- Lean core's project-local natural distance, shared with TerminatingLimit. -/
abbrev Nat.dist := Classification.General.TerminatingLimit.dist

namespace Classification.General.GridContinuity

open Mass TerminatingLimit

variable {b H k d x y i : Nat} {z : Weight}

/-- The exact increment over a full depth-k cylinder on a depth-(k+d) grid. -/
theorem cylinder (hb : 2 ≤ b) (hz : z.Valid) (hi : i < b^k) (d : Nat) :
    cumulative z b (k+d) ((i+1)*b^d) =
      cumulative z b (k+d) (i*b^d) + levelMass z b k i * (geom z b)^d := by
  have hp : 0 < b := by omega
  have he : cumulative z b k (i+1) = cumulative z b k i + levelMass z b k i := by
    rw [← levelMass_cumulative hb hz (show i+1 ≤ b^k from hi),
        ← levelMass_cumulative hb hz (Nat.le_of_lt hi), sumLevels]
  rw [cumulative_refine z hp (show i+1 ≤ b^k from hi),
      cumulative_refine z hp (Nat.le_of_lt hi), he, Nat.add_mul]

private theorem cell_top (hi : i < b^k) (d : Nat) : (i+1)*b^d ≤ b^(k+d) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ hi

/-- A short interval meets at most two adjacent cylinders. The two
increments are each at most the maximal digit weight to the power k,
times the total mass of the remaining d digits. -/
theorem short_bound (hb : 2 ≤ b) (hz : z.Valid) (hxy : x ≤ y) (hy : y ≤ b^(k+d))
    (short : y-x ≤ b^d) :
    cumulative z b (k+d) y - cumulative z b (k+d) x ≤
      2 * (z.q^(b-1))^k * (geom z b)^d := by
  by_cases eq : x = y
  · rw [eq, Nat.sub_self]
    exact Nat.zero_le _
  have hp : 0 < b := by omega
  have hw : 0 < b^d := Nat.pow_pos hp
  let i := x / b^d
  have hi : i < b^k := by
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    rw [← Nat.pow_add]
    omega
  have hlo : i*b^d ≤ x := Nat.div_mul_le_self _ _
  have hnext : x < (i+1)*b^d := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
  have hleft := cumulative_mono hz hp hlo (Nat.le_trans hxy hy)
  have hfirst := cylinder hb hz hi d
  have hcap := Nat.mul_le_mul_right ((geom z b)^d) (levelMass_le hb hz hi)
  rw [Nat.mul_assoc 2]
  by_cases one : y ≤ (i+1)*b^d
  · have hright := cumulative_mono hz hp one (cell_top hi d)
    omega
  have hi' : i+1 < b^k := by
    apply Nat.lt_of_mul_lt_mul_right (a := b^d)
    rw [← Nat.pow_add]
    omega
  have htwo : y ≤ (i+1+1)*b^d := by
    rw [Nat.succ_mul (i+1)]
    omega
  have hright := cumulative_mono hz hp htwo (cell_top hi' d)
  have hsecond := cylinder hb hz hi' d
  have hcap' := Nat.mul_le_mul_right ((geom z b)^d) (levelMass_le hb hz hi')
  omega

/-- A long interval contains at least one aligned cell of width b^d.
Each such cell has a positive integer leading weight. -/
theorem long_bound (hb : 2 ≤ b) (hz : z.Valid) (hy : y ≤ b^(k+d))
    (long : 2 * b^d ≤ y-x) :
    (geom z b)^d ≤ cumulative z b (k+d) y - cumulative z b (k+d) x := by
  have hp : 0 < b := by omega
  have hw : 0 < b^d := Nat.pow_pos hp
  let i := x / b^d + 1
  have hlo : x ≤ i*b^d :=
    Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _))
  have hhi : (i+1)*b^d ≤ y := by
    have h := Nat.div_mul_le_self x (b^d)
    unfold i
    rw [Nat.succ_mul (x / b^d + 1), Nat.succ_mul (x / b^d)]
    omega
  have hi : i < b^k := by
    rw [Nat.pow_add] at hy
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hhi hy) hw
  have hleft := cumulative_mono hz hp hlo
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ i)) (cell_top hi d))
  have hright := cumulative_mono hz hp hhi hy
  have hmass := cylinder hb hz hi d
  have pos : 0 < levelMass z b k i := Nat.mul_pos (Nat.pow_pos hz.1) (Nat.pow_pos hz.qpos)
  have hmin := Nat.le_mul_of_pos_left ((geom z b)^d) pos
  omega

/-- A uniform modulus for the map from normalized position to mass.
The auxiliary weight compares the largest digit weight to the digit total. -/
theorem forward (hb : 2 ≤ b) (hz : z.Valid) (M : Nat) :
    ∃ k : Nat, ∀ H : Nat, k ≤ H → ∀ x y : Nat, x ≤ y → y ≤ b^H →
      y-x ≤ b^(H-k) →
      M * (cumulative z b H y - cumulative z b H x) ≤ (geom z b)^H := by
  let p := z.q^(b-1)
  let k := 2*M*p
  have hp : 0 < p := Nat.pow_pos hz.qpos
  have aux : Weight.Valid ⟨p, geom z b⟩ := ⟨hp, CellPrice.geom_gap hb hz⟩
  have decay : 2*M*p^k ≤ (geom z b)^k := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.mul_right_comm]
    exact inverse_power aux k
  refine ⟨k, ?_⟩
  intro H hk x y hxy hy short
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left] at short
  apply Nat.le_trans (Nat.mul_le_mul_left M (short_bound hb hz hxy hy short))
  rw [Nat.pow_add]
  calc
    _ = (2*M*p^k) * (geom z b)^d := by unfold p; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ decay

/-- The reciprocal modulus is explicit. At distance at least b^(-k) the
normalized mass distance is at least 1 / (geom z b)^(k+1). -/
theorem backward (hb : 2 ≤ b) (hz : z.Valid) (hk : k+1 ≤ H) (hy : y ≤ b^H)
    (long : b^(H-k) ≤ y-x) :
    (geom z b)^H ≤ (geom z b)^(k+1) * (cumulative z b H y - cumulative z b H x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show k+1+d-k = d+1 by omega, Nat.pow_succ, Nat.mul_comm (b^d)] at long
  have htwo := Nat.le_trans (Nat.mul_le_mul_right (b^d) hb) long
  rw [Nat.pow_add (geom z b) (k+1) d]
  exact Nat.mul_le_mul_left _ (long_bound hb hz hy htwo)

private theorem distance_of_le (hxy : x ≤ y) : Nat.dist x y = y-x := by
  unfold Nat.dist dist
  omega

private theorem distance_comm (x y : Nat) : Nat.dist x y = Nat.dist y x := by
  unfold Nat.dist dist
  omega

/-- Absolute-distance form, with no prescribed order of the two points. -/
theorem forward_dist (hb : 2 ≤ b) (hz : z.Valid) (M : Nat) :
    ∃ k : Nat, ∀ H : Nat, k ≤ H → ∀ x y : Nat, x ≤ b^H → y ≤ b^H →
      Nat.dist x y ≤ b^(H-k) →
      M * Nat.dist (cumulative z b H x) (cumulative z b H y) ≤ (geom z b)^H := by
  obtain ⟨k, bound⟩ := forward hb hz M
  refine ⟨k, ?_⟩
  intro H hk x y hx hy close
  have hp : 0 < b := by omega
  rcases Nat.le_total x y with h | h
  · rw [distance_of_le h] at close
    rw [distance_of_le (cumulative_mono hz hp h hy)]
    exact bound H hk x y h hy close
  · rw [distance_comm, distance_of_le h] at close
    rw [distance_comm, distance_of_le (cumulative_mono hz hp h hx)]
    exact bound H hk y x h hx close

theorem backward_dist (hb : 2 ≤ b) (hz : z.Valid) (hk : k+1 ≤ H)
    (hx : x ≤ b^H) (hy : y ≤ b^H) (long : b^(H-k) ≤ Nat.dist x y) :
    (geom z b)^H ≤ (geom z b)^(k+1) *
      Nat.dist (cumulative z b H x) (cumulative z b H y) := by
  have hp : 0 < b := by omega
  rcases Nat.le_total x y with h | h
  · rw [distance_of_le h] at long
    rw [distance_of_le (cumulative_mono hz hp h hy)]
    exact backward hb hz hk hy long
  · rw [distance_comm, distance_of_le h] at long
    rw [distance_comm, distance_of_le (cumulative_mono hz hp h hx)]
    exact backward hb hz hk hx long

/-- A mass error smaller by one reciprocal unit forces a strict bound on
the position error, even for points in different adjacent cells. -/
theorem inverse_dist (hb : 2 ≤ b) (hz : z.Valid) (hk : k+1 ≤ H)
    (hx : x ≤ b^H) (hy : y ≤ b^H)
    (small : ((geom z b)^(k+1)+1) *
      Nat.dist (cumulative z b H x) (cumulative z b H y) ≤ (geom z b)^H) :
    Nat.dist x y < b^(H-k) := by
  apply Nat.lt_of_not_ge
  intro long
  have lower := backward_dist hb hz hk hx hy long
  have hp : 0 < (geom z b)^H := Nat.pow_pos (geom_pos hz (by omega))
  rw [Nat.succ_mul] at small
  have he : Nat.dist (cumulative z b H x) (cumulative z b H y) = 0 := by omega
  rw [he, Nat.mul_zero] at lower
  omega

/-- The absolute error is little-o of its unit, with reciprocal integers
as tolerances. Both scales and positions can vary at every index. -/
def Vanishing (unit X Y : Nat → Nat) : Prop :=
  ∀ M : Nat, Eventually fun n => M * Nat.dist (X n) (Y n) ≤ unit n

variable {depth X Y : Nat → Nat}

theorem position_iff_mesh (hb : 2 ≤ b) (deep : Deep depth) :
    Vanishing (fun n => b^(depth n)) X Y ↔
      ∀ k : Nat, Eventually fun n => Nat.dist (X n) (Y n) ≤ b^(depth n - k) := by
  have hp : 0 < b := by omega
  constructor
  · intro h k
    apply ((deep k).and (h (b^k))).imp
    rintro n ⟨hk, small⟩
    apply Nat.le_of_mul_le_mul_left (c := b^k) _ (Nat.pow_pos hp)
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
    exact small
  · intro h M
    apply ((deep M).and (h M)).imp
    rintro n ⟨hk, small⟩
    have hle := Nat.mul_le_mul (Nat.le_of_lt (pow_grows hb M)) small
    rwa [← Nat.pow_add, Nat.add_sub_of_le hk] at hle

/-- A changing pair on grids of increasing depth has vanishing normalized
position distance exactly when its normalized mass distance vanishes. -/
theorem vanishing_iff (hb : 2 ≤ b) (hz : z.Valid) (deep : Deep depth)
    (inside : Eventually fun n => X n ≤ b^(depth n) ∧ Y n ≤ b^(depth n)) :
    Vanishing (fun n => b^(depth n)) X Y ↔
      Vanishing (fun n => (geom z b)^(depth n))
        (fun n => cumulative z b (depth n) (X n))
        (fun n => cumulative z b (depth n) (Y n)) := by
  rw [position_iff_mesh hb deep]
  constructor
  · intro pos M
    obtain ⟨k, bound⟩ := forward_dist hb hz M
    apply ((deep k).and (inside.and (pos k))).imp
    rintro n ⟨hk, ⟨hx, hy⟩, close⟩
    exact bound _ hk _ _ hx hy close
  · intro mass k
    apply ((deep (k+1)).and (inside.and (mass ((geom z b)^(k+1)+1)))).imp
    rintro n ⟨hk, ⟨hx, hy⟩, close⟩
    exact Nat.le_of_lt (inverse_dist hb hz hk hx hy close)

/-- Apply the equivalence to a fixed terminating point p / b^d. The target
mass is computed once at its own depth and then rescaled exactly. -/
theorem converges_iff (hb : 2 ≤ b) (hz : z.Valid) (deep : Deep depth)
    (inside : Eventually fun n => X n ≤ b^(depth n)) {p : Nat} (hp : p ≤ b^d) :
    Converges b depth X d p ↔
      Vanishing (fun n => (geom z b)^(depth n))
        (fun n => cumulative z b (depth n) (X n))
        (fun n => cumulative z b d p * (geom z b)^(depth n-d)) := by
  let Y := fun n => p * b^(depth n-d)
  have target : Eventually fun n => Y n ≤ b^(depth n) := by
    apply (deep d).imp
    intro n hn
    have h := Nat.mul_le_mul_right (b^(depth n-d)) hp
    rwa [← Nat.pow_add, Nat.add_sub_of_le hn] at h
  have exactMass : Eventually fun n =>
      cumulative z b (depth n) (Y n) = cumulative z b d p * (geom z b)^(depth n-d) := by
    apply (deep d).imp
    intro n hn
    have h := cumulative_refine z (by omega : 0 < b) hp (depth n-d)
    rwa [Nat.add_sub_of_le hn] at h
  change (∀ k, Eventually fun n => Nat.dist (X n) (Y n) ≤ b^(depth n-k)) ↔ _
  rw [← position_iff_mesh hb deep, vanishing_iff hb hz deep (inside.and target)]
  constructor
  · intro h M
    apply (exactMass.and (h M)).imp
    rintro n ⟨eq, near⟩
    dsimp only at near ⊢
    rwa [← eq]
  · intro h M
    apply (exactMass.and (h M)).imp
    rintro n ⟨eq, near⟩
    dsimp only at near ⊢
    rwa [eq]

end Classification.General.GridContinuity
