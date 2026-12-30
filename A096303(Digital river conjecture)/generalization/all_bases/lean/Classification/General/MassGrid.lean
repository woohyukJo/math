import Classification.General.Mass

/-!
Exact Bernoulli mass on b-adic grids. A cut i / b^d is represented by
its numerator i. Its cumulative mass has denominator (geom z b)^d.
-/

namespace Classification.General.Mass

/-- Sum of the weights of digits strictly smaller than i, scaled by q^(b−1). -/
def before (z : Weight) (b i : Nat) := geom z i * z.q^(b-i)

def digit (z : Weight) (b i : Nat) := scaled z (b-1) i

/-- Split at the leading digit. Include all preceding cylinders, then
    recurse on the remainder with its digit weight. At the upper endpoint
    the leading quotient is b and the remainder contributes zero. -/
def cumulative (z : Weight) (b : Nat) : Nat → Nat → Nat
  | 0, i => i
  | d+1, i =>
    let a := i / b^d
    before z b a * (geom z b)^d + digit z b a * cumulative z b d (i % b^d)

variable {z : Weight} {b d i j : Nat}

theorem before_zero (z : Weight) (b : Nat) : before z b 0 = 0 := by
  simp [before, geom]

theorem before_all (z : Weight) (b : Nat) : before z b b = geom z b := by
  simp [before]

theorem before_succ (hz : z.Valid) (hi : i < b) :
    before z b (i+1) = before z b i + digit z b i := by
  have eq : b-i = b-(i+1)+1 := by omega
  unfold before digit scaled
  rw [geom_succ hz, Nat.add_mul, eq, Nat.pow_succ, show b-1-i = b-(i+1) by omega]
  ac_rfl

theorem before_mono (hz : z.Valid) (hij : i ≤ j) (hj : j ≤ b) :
    before z b i ≤ before z b j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [← Nat.add_assoc, before_succ hz (by omega)]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem digit_pos (hz : z.Valid) (b i : Nat) : 0 < digit z b i :=
  Nat.mul_pos (Nat.pow_pos hz.1) (Nat.pow_pos hz.qpos)

theorem cumulative_zero (z : Weight) (b d : Nat) : cumulative z b d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [cumulative, before_zero, ih]

theorem cumulative_top (z : Weight) (hb : 0 < b) (d : Nat) :
    cumulative z b d (b^d) = (geom z b)^d := by
  induction d with
  | zero => rfl
  | succ d =>
    rw [cumulative, Nat.pow_succ', Nat.mul_div_left _ (Nat.pow_pos hb),
      Nat.mul_mod_left, cumulative_zero, before_all, Nat.mul_zero, Nat.add_zero,
      Nat.pow_succ']

theorem cumulative_strict (hz : z.Valid) (hb : 0 < b) (hij : i < j) (hj : j ≤ b^d) :
    cumulative z b d i < cumulative z b d j := by
  induction d generalizing i j with
  | zero => exact hij
  | succ d ih =>
    have hp : 0 < b^d := Nat.pow_pos hb
    have hdiv : i / b^d ≤ j / b^d :=
      (Nat.le_div_iff_mul_le hp).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_of_lt hij))
    have hjb : j / b^d ≤ b := by
      rw [Nat.pow_succ'] at hj
      exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ _) hj) hp
    have hi : i / b^d < b := by
      rw [Nat.pow_succ'] at hj
      exact (Nat.div_lt_iff_lt_mul hp).mpr (Nat.lt_of_lt_of_le hij hj)
    simp only [cumulative]
    rcases Nat.le_iff_lt_or_eq.mp hdiv with lt | eq
    · have last := ih (Nat.mod_lt i hp) (Nat.le_refl _)
      rw [cumulative_top z hb] at last
      apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_left last (digit_pos hz b (i/b^d))) _)
      rw [← Nat.add_mul, ← before_succ hz hi]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (before_mono hz lt hjb))
        (Nat.le_add_right _ _)
    · have hr : i % b^d < j % b^d := by
        have hi' := Nat.div_add_mod i (b^d)
        have hj' := Nat.div_add_mod j (b^d)
        rw [eq] at hi'
        omega
      rw [eq]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
        (ih hr (Nat.le_of_lt (Nat.mod_lt j hp))) (digit_pos hz _ _)) _

theorem cumulative_mono (hz : z.Valid) (hb : 0 < b) (hij : i ≤ j) (hj : j ≤ b^d) :
    cumulative z b d i ≤ cumulative z b d j := by
  rcases Nat.le_iff_lt_or_eq.mp hij with lt | rfl
  · exact Nat.le_of_lt (cumulative_strict hz hb lt hj)
  · exact Nat.le_refl _

/-- Refining a cut leaves its normalized cumulative mass unchanged. -/
theorem cumulative_refine (z : Weight) (hb : 0 < b) (hi : i ≤ b^d) (k : Nat) :
    cumulative z b (d+k) (i*b^k) = cumulative z b d i * (geom z b)^k := by
  induction d generalizing i with
  | zero =>
    rw [Nat.pow_zero] at hi
    rw [Nat.zero_add]
    rcases Nat.le_iff_lt_or_eq.mp hi with lt | rfl
    · rw [show i = 0 by omega, Nat.zero_mul, cumulative_zero, cumulative_zero, Nat.zero_mul]
    · rw [Nat.one_mul, cumulative_top z hb]
      simp [cumulative]
  | succ d ih =>
    have hp : 0 < b^k := Nat.pow_pos hb
    rw [Nat.succ_add, cumulative, cumulative,
      Nat.pow_add, Nat.mul_div_mul_right _ _ hp, Nat.mul_mod_mul_right,
      ih (Nat.le_of_lt (Nat.mod_lt i (Nat.pow_pos hb))), Nat.pow_add,
      Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]

theorem cumulative_first (z : Weight) (b i : Nat) :
    cumulative z b 1 i = before z b i := by
  simp [cumulative, Nat.mod_one]

/-- Multiplication by q−n telescopes the first i digit weights. -/
theorem before_telescope (hz : z.Valid) (hi : i ≤ b) :
    before z b i * (z.q-z.n) = z.q^b - scaled z b i := by
  have eq : scaled z b i + before z b i * (z.q-z.n) = z.q^b := by
    rw [scaled, before, geom_eq_sum hz, Nat.mul_right_comm (geomSum z i),
      ← Nat.add_mul, ← geom_identity hz, Nat.mul_comm, Nat.pow_sub_mul_pow _ hi]
  omega

theorem before_tail (hz : z.Valid) (hi : i ≤ b) :
    (geom z b - before z b i) * (z.q-z.n) = scaled z b i - z.n^b := by
  have up : scaled z b i ≤ z.q^b := by
    calc
      scaled z b i ≤ scaled z b 0 := scaled_antitone hz (Nat.zero_le _) hi
      _ = z.q^b := by simp [scaled]
  have full := before_telescope hz (Nat.le_refl b)
  rw [before_all, show scaled z b b = z.n^b by simp [scaled]] at full
  rw [Nat.sub_mul, full, before_telescope hz hi]
  omega

variable {r : Request} {k : Nat}

private theorem cleared_time (hz : z.Valid) (hk : k ≤ r.u) (hv : r.v ≤ r.b) :
    z.q^(r.u-k) * before z r.b r.v * ((z.q-z.n)*z.q^k) =
    (z.q^r.v-z.n^r.v) * z.q^(r.b+r.u-r.v) := by
  have hg : geom z r.v * (z.q-z.n) = z.q^r.v-z.n^r.v := by
    rw [geom_eq_sum hz, geom_identity hz, Nat.add_sub_cancel_left]
  rw [before, show r.b+r.u-r.v = (r.b-r.v)+((r.u-k)+k) by omega,
    Nat.pow_add z.q (r.b-r.v), Nat.pow_add z.q (r.u-k), ← hg]
  ac_rfl

private theorem cleared_position (hz : z.Valid) (hk : k ≤ r.u) (hw : k+r.w ≤ r.b) :
    z.n^(r.u-k) * (geom z r.b - before z r.b (k+r.w)) * ((z.q-z.n)*z.q^k) =
    gapRight r z - scaled z (r.b+r.u) (r.b+r.u-k) := by
  rw [← Nat.mul_assoc, Nat.mul_assoc _ (geom z r.b - _), before_tail hz hw,
    Nat.mul_sub_left_distrib, Nat.sub_mul, gapRight, scaled, scaled, scaled]
  congr 1
  · rw [show r.b+r.u-(r.u+r.w) = (r.b-(k+r.w))+k by omega,
      show r.u+r.w = (r.u-k)+(k+r.w) by omega, Nat.pow_add z.q (r.b-(k+r.w)),
      Nat.pow_add z.n (r.u-k)]
    ac_rfl
  · rw [show r.b+r.u-(r.b+r.u-k) = k by omega,
      show r.b+r.u-k = r.u-k+r.b by omega, Nat.pow_add]

/-- The scalar gap excludes the hit directly in the same Bernoulli mass
    coordinates as the interval test. The multiplier is z^(k−u), where
    k = a−d. Both masses here have common denominator geom z b. -/
theorem Scalar.mass_gap (h : Scalar r z) (hk : k ≤ r.h) :
    z.q^(r.u-k) * before z r.b r.v <
      z.n^(r.u-k) * (geom z r.b - before z r.b (k+r.w)) := by
  have hu := Nat.le_trans hk h.shape.2.2.1
  have hv := h.shape.2.2.2.2.2.1
  have hw := h.shape.2.2.2.2.2.2.1
  apply Nat.lt_of_not_le
  intro hit
  have bad := Nat.mul_le_mul_right ((z.q-z.n)*z.q^k) hit
  rw [cleared_time h.weight hu (Nat.le_of_lt hv),
    cleared_position h.weight hu (by omega)] at bad
  exact Nat.not_le_of_gt (Nat.lt_sub_of_add_lt (h.gap k hk)) bad

/-- The same strict comparison at any common refinement of the cuts. -/
theorem Scalar.refined_gap (h : Scalar r z) (hk : k ≤ r.h) (d : Nat) :
    z.q^(r.u-k) * cumulative z r.b (1+d) (r.v*r.b^d) <
      z.n^(r.u-k) * (cumulative z r.b (1+d) (r.b^(1+d)) -
        cumulative z r.b (1+d) ((k+r.w)*r.b^d)) := by
  have hb : 0 < r.b := Nat.lt_of_lt_of_le (by decide) h.shape.1
  have hv := h.shape.2.2.2.2.2.1
  have hw := h.shape.2.2.2.2.2.2.1
  have hv' : r.v ≤ r.b^1 := by rw [Nat.pow_one]; omega
  have hw' : k+r.w ≤ r.b^1 := by rw [Nat.pow_one]; omega
  rw [cumulative_refine z hb hv', cumulative_top z hb, cumulative_refine z hb hw',
    cumulative_first, cumulative_first, Nat.pow_add, Nat.pow_one, ← Nat.sub_mul,
    ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (h.mass_gap hk) (Nat.pow_pos (geom_pos h.weight hb))

end Classification.General.Mass
