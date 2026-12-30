import Classification.General.LevelPair
import Classification.General.GridContinuity

/-!
Recover a single rational multiplier from approximate mass comparisons
on fixed grids. Only the normalizing sequence Z must eventually be
positive. Neither an upper bound on Y/Z nor a common rate of convergence
across the levels is required.
-/

namespace Classification.General.MassRatioLimit

open GridContinuity TerminatingLimit Mass LevelPair

variable {Z Y X W : Nat → Nat} {a b c d P Q R S : Nat}

theorem scale_right (h : Vanishing Z X Y) (m : Nat) :
    Vanishing Z (fun k => X k*m) (fun k => Y k*m) := by
  intro M
  apply (h (M*m)).imp
  intro k hk
  change M * dist (X k*m) (Y k*m) ≤ Z k
  rw [dist_mul, Nat.mul_comm (dist _ _) m, ← Nat.mul_assoc]
  exact hk

theorem reverse (h : Vanishing Z X Y) : Vanishing Z Y X := by
  intro M
  apply (h M).imp
  intro k hk
  unfold Nat.dist dist at *
  rwa [Nat.add_comm (Y k-X k)]

theorem trans (h : Vanishing Z X Y) (g : Vanishing Z Y W) : Vanishing Z X W := by
  intro M
  apply ((h (2*M)).and (g (2*M))).imp
  rintro k ⟨left, right⟩
  have tri : Nat.dist (X k) (W k) ≤ Nat.dist (X k) (Y k) + Nat.dist (Y k) (W k) := by
    unfold Nat.dist dist
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left M tri)
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at left right
  omega

/-- Separated integer multiples of Z cannot occur on opposite sides
    of a pair differing by o(Z). -/
theorem sandwich (positive : Eventually fun k => 0 < Z k) (h : Vanishing Z X Y)
    (left : Eventually fun k => a*Z k ≤ X k) (right : Eventually fun k => Y k ≤ b*Z k) :
    a ≤ b := by
  obtain ⟨k, hk⟩ := (positive.and (h 2)).and (left.and right)
  obtain ⟨⟨pos, close⟩, lo, hi⟩ := hk k (Nat.le_refl _)
  apply Nat.le_of_not_gt
  intro bad
  have gap := Nat.mul_le_mul_right (Z k) bad
  rw [Nat.succ_mul] at gap
  unfold Nat.dist dist at close
  omega

theorem exact_multiple (positive : Eventually fun k => 0 < Z k)
    (h : Vanishing Z (fun k => a*Z k) (fun k => b*Z k)) : a = b := by
  have refl (n : Nat) : Eventually fun k => n*Z k ≤ n*Z k :=
    ⟨0, fun _ _ => Nat.le_refl _⟩
  exact Nat.le_antisymm (sandwich positive h (refl a) (refl b))
    (sandwich positive (reverse h) (refl b) (refl a))

/-- The multiplier-free cross product of two approximate relations is
    an exact identity between their fixed integer coefficients. -/
theorem cross (positive : Eventually fun k => 0 < Z k)
    (first : Vanishing Z (fun k => Z k*a) (fun k => Y k*b))
    (second : Vanishing Z (fun k => Z k*c) (fun k => Y k*d)) :
    b*c = a*d := by
  have l := scale_right second b
  have r := scale_right first d
  have l' : Vanishing Z (fun k => b*c*Z k) (fun k => b*d*Y k) := by
    have mul (x c : Nat) : x*c*b = b*c*x := by ac_rfl
    simpa only [mul] using l
  have r' : Vanishing Z (fun k => a*d*Z k) (fun k => b*d*Y k) := by
    have mul (x c : Nat) : x*c*d = c*d*x := by ac_rfl
    simpa only [mul] using r
  exact exact_multiple positive (trans l' (reverse r'))

theorem denominator_pos (positive : Eventually fun k => 0 < Z k) (ha : 0 < a)
    (h : Vanishing Z (fun k => Z k*a) (fun k => Y k*b)) : 0 < b := by
  apply Nat.zero_lt_of_ne_zero
  intro eq
  have bad : Vanishing Z (fun k => a*Z k) (fun k => 0*Z k) := by
    simpa only [eq, Nat.mul_zero, Nat.zero_mul, Nat.mul_comm _ a] using h
  exact Nat.ne_of_gt ha (exact_multiple positive bad)

theorem lower (positive : Eventually fun k => 0 < Z k)
    (ratio : Vanishing Z (fun k => P*Z k) (fun k => Q*Y k))
    (bound : Eventually fun k => R*Z k ≤ S*Y k) : R*Q ≤ S*P := by
  apply sandwich positive (reverse (scale_right ratio S))
  · apply bound.imp
    intro k hk
    change R*Q*Z k ≤ Q*Y k*S
    rw [Nat.mul_right_comm R, Nat.mul_right_comm Q, Nat.mul_comm Q, Nat.mul_right_comm S Q]
    exact Nat.mul_le_mul_right Q hk
  · exact ⟨0, fun k _ => Nat.le_of_eq (by ac_rfl)⟩

theorem upper (positive : Eventually fun k => 0 < Z k)
    (ratio : Vanishing Z (fun k => P*Z k) (fun k => Q*Y k))
    (bound : Eventually fun k => S*Y k ≤ R*Z k) : S*P ≤ R*Q := by
  apply sandwich positive (scale_right ratio S)
  · exact ⟨0, fun k _ => Nat.le_of_eq (by ac_rfl)⟩
  · apply bound.imp
    intro k hk
    change Q*Y k*S ≤ R*Q*Z k
    rw [Nat.mul_right_comm R, Nat.mul_right_comm Q, Nat.mul_comm Q, Nat.mul_right_comm S Q]
    exact Nat.mul_le_mul_right Q hk

theorem transfer (hQ : 0 < Q)
    (ratio : Vanishing Z (fun k => P * Z k) (fun k => Q * Y k))
    (price : P * S = Q * R) :
    Vanishing Z (fun k => R * Z k) (fun k => S * Y k) := by
  intro M
  apply (scale_right ratio S M).imp
  intro k hk
  change M * Nat.dist (P*Z k*S) (Q*Y k*S) ≤ Z k at hk
  rw [Nat.mul_right_comm P, price, Nat.mul_assoc, Nat.mul_comm Q,
    show Q*Y k*S = S*Y k*Q by ac_rfl, Nat.dist, dist_mul, ← Nat.mul_assoc] at hk
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ hQ) hk

variable {n i m j H C : Nat} {z : Weight} {D p : Nat → Nat → Nat}

def deltaOut (b : Nat) (z : Weight) (n i m j H : Nat) :=
  cumulative z b H (lift b H m j) - cumulative z b H (lift b H n i)

def deltaTime (b : Nat) (z : Weight) (D p : Nat → Nat → Nat) (n i m j H : Nat) :=
  cumulative z b H (lift b H (D m j) (p m j)) -
    cumulative z b H (lift b H (D n i) (p n i))

/-- For each fixed pair one may choose its own common grid. Only the
    multipliers and the scale of the error depend on the sample. -/
structure ApproxEq (b : Nat) (z : Weight) (D p : Nat → Nat → Nat)
    (Z Y : Nat → Nat) (n i m j H : Nat) : Prop where
  level₁ : n ≤ H
  level₂ : m ≤ H
  clock₁ : D n i ≤ H
  clock₂ : D m j ≤ H
  delta : Vanishing Z (fun k => Z k * deltaOut b z n i m j H)
    (fun k => Y k * deltaTime b z D p n i m j H)

def ApproximateLaw (b : Nat) (z : Weight) (D p : Nat → Nat → Nat)
    (Z Y : Nat → Nat) :=
  ∀ n i m, Interior b n i → n < m →
    ∃ H, ApproxEq b z D p Z Y n i m (next b n i m) H

theorem deltaOut_pos (hb : 2 ≤ b) (hz : z.Valid) (hi : Interior b n i)
    (hn : n < m) (hm : m ≤ H) : 0 < deltaOut b z n i m (next b n i m) H := by
  have bp : 0 < b := by omega
  have lt : lift b H n i < lift b H m (next b n i m) := by
    rw [lift_next (Nat.le_of_lt hn) hm]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos bp)
  have top := lift_le hm (Nat.le_of_lt (next_interior hb hi hn).2)
  exact Nat.sub_pos_of_lt (cumulative_strict hz bp lt top)

theorem ApproxEq.exact (h : ApproxEq b z D p Z Y n i m j H)
    (positive : Eventually fun k => 0 < Z k)
    (ratio : Vanishing Z (fun k => P*Z k) (fun k => Q*Y k)) :
    MassEq b z P Q D p n i m j H := by
  have form : Vanishing Z (fun k => Z k*P) (fun k => Y k*Q) := by
    simpa only [Nat.mul_comm P, Nat.mul_comm Q] using ratio
  exact ⟨h.level₁, h.level₂, h.clock₁, h.clock₂, cross positive form h.delta⟩

/-- The reference pair (1/b, 1/b + 1/b²) determines a positive slope.
    Every other relation follows from that same ratio. -/
theorem common_ratio (hb : 2 ≤ b) (hz : z.Valid) (positive : Eventually fun k => 0 < Z k)
    (law : ApproximateLaw b z D p Z Y) :
    ∃ P Q, 0 < P ∧ 0 < Q ∧ AdjacentLaw b z P Q D p ∧
      Vanishing Z (fun k => P * Z k) (fun k => Q * Y k) := by
  have one : Interior b 1 1 := ⟨Nat.zero_lt_one, by rw [Nat.pow_one]; exact hb⟩
  obtain ⟨H, base⟩ := law 1 1 2 one (by decide)
  let P := deltaOut b z 1 1 2 (next b 1 1 2) H
  let Q := deltaTime b z D p 1 1 2 (next b 1 1 2) H
  have hp : 0 < P := deltaOut_pos hb hz one (by decide) base.level₂
  have hq : 0 < Q := denominator_pos positive hp base.delta
  have ratio : Vanishing Z (fun k => P * Z k) (fun k => Q * Y k) := by
    simp only [Nat.mul_comm P, Nat.mul_comm Q]
    exact base.delta
  refine ⟨P, Q, hp, hq, ?_, ratio⟩
  intro n i m hi hn
  obtain ⟨h, eq⟩ := law n i m hi hn
  exact ⟨h, eq.exact positive ratio⟩

/-- With the digit bound on the inverse, the varying multipliers converge
    in the same sense to the price of one aligned line. -/
theorem line_limit {r : Request} (hb : 2 ≤ r.b) (hz : z.Valid) (A : Int)
    (inv : Inverse r.b C D p) (positive : Eventually fun k => 0 < Z k)
    (law : ApproximateLaw r.b z D p Z Y) :
    ∃ n i m k, Pair r.b D p n i m k ∧
      let price := LinePrice.line r z A (A + digits r.b i - digits r.b (p n i)) ((k : Int)-m)
      Vanishing Z (fun l => price.num * Z l) (fun l => price.den * Y l) := by
  obtain ⟨P, Q, _, hq, exactLaw, ratio⟩ := common_ratio hb hz positive law
  obtain ⟨n, i, m, k, pair, _, price⟩ := exactLaw.line_price inv hb hz A hq
  exact ⟨n, i, m, k, pair, transfer hq ratio price⟩

end Classification.General.MassRatioLimit
