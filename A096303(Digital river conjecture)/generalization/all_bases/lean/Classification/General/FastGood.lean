import Classification.General.GoodLevels

/-!
The sharp good-level estimate of FastLines §1, formula (5). We work
with unnormalized integer weights at a common digit depth. The geometric
tail is carried through each digit extension with cleared denominators.
-/

namespace Classification.General.FastGood

open Mass

variable {b v p x y : Nat} {z : Weight}

/-- Include zero vacuously. It belongs to the initial segment when the
mass of levels passed on positive jumps is counted. -/
def Good (b v y : Nat) : Prop :=
  ∀ x : Nat, x < y → b * digits b x ≤ b * (digits b y + v*(b-1)) + (y-x)

instance (b v y : Nat) : Decidable (Good b v y) := by unfold Good; infer_instance

def keptWeight (z : Weight) (b v p y : Nat) :=
  if Good b v y then levelMass z b p y else 0

def lostWeight (z : Weight) (b v p y : Nat) :=
  if Good b v y then 0 else levelMass z b p y

def keptMass (z : Weight) (b v p : Nat) := sumLevels (keptWeight z b v p) (b^p)
def lostMass (z : Weight) (b v p : Nat) := sumLevels (lostWeight z b v p) (b^p)

theorem partition (hb : 2 ≤ b) (hz : z.Valid) (v p : Nat) :
    keptMass z b v p + lostMass z b v p = (geom z b)^p := by
  rw [keptMass, lostMass, ← sumLevels_plus, ← levelMass_total hb hz]
  apply sumLevels_congr
  intro y _
  unfold keptWeight lostWeight
  split <;> simp

theorem good_short (hb : 2 ≤ b) (hp : p ≤ v) (hy : y < b^p) : Good b v y := by
  intro x hx
  have hd := digits_power_bound hb (Nat.lt_trans hx hy)
  rw [Nat.mul_comm] at hd
  have hle := Nat.mul_le_mul_right (b-1) hp
  exact Nat.le_trans (Nat.mul_le_mul_left b (by omega)) (Nat.le_add_right _ _)

theorem zero_loss (hb : 2 ≤ b) (hp : p ≤ v) : lostMass z b v p = 0 := by
  have h : lostMass z b v p = sumLevels (fun _ => 0) (b^p) :=
    sumLevels_congr (fun _ hy => if_pos (good_short hb hp hy))
  rw [h, sumLevels_const, Nat.mul_zero]

/-- Outside the first b*(b-1)*(p-v) places of a new cylinder, a smaller
leading digit cannot cause an additional failure of the level condition. -/
theorem Good.prefix (good : Good b v y) (hb : 2 ≤ b) {a : Nat} (ha : a < b)
    (hy : y < b^p) (far : b*(b-1)*(p-v) ≤ y) : Good b v (a*b^p+y) := by
  intro x hx
  rw [digits_prefix hb a p y hy, digits_small hb a ha]
  by_cases same : a*b^p ≤ x
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le same
    have hu : u < y := by omega
    have h := good u hu
    rw [digits_prefix hb a p u (Nat.lt_trans hu hy), digits_small hb a ha,
        Nat.add_assoc a (digits b y), Nat.mul_add b a, Nat.mul_add b a]
    omega
  · have hp : 0 < b^p := Nat.pow_pos (by omega)
    have hq : x / b^p < a := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have hr := Nat.mod_lt x hp
    have he := digits_prefix hb (x / b^p) p _ hr
    rw [Nat.mul_comm (x / b^p), Nat.div_add_mod, digits_small hb _ (Nat.lt_trans hq ha)] at he
    have hcap := digits_power_bound hb hr
    rw [Nat.mul_comm] at hcap
    have hcount := Nat.mul_le_mul_right (b-1) (by omega : p ≤ v+(p-v))
    rw [Nat.add_mul, Nat.mul_comm (p-v)] at hcount
    have hle : digits b x ≤ a + digits b y + v*(b-1) + (b-1)*(p-v) := by omega
    apply Nat.le_trans (Nat.mul_le_mul_left b hle)
    rw [Nat.mul_add b _ ((b-1)*(p-v)), ← Nat.mul_assoc b (b-1)]
    omega

private theorem lost_weight_prefix (hb : 2 ≤ b) (hz : z.Valid) {a : Nat} (ha : a < b)
    (hy : y < b^p) (v : Nat) :
    lostWeight z b v (p+1) (a*b^p+y) ≤ digit z b a *
      (lostWeight z b v p y + if y < b*(b-1)*(p-v) then (z.q^(b-1))^p else 0) := by
  unfold lostWeight
  by_cases new : Good b v (a*b^p+y)
  · rw [if_pos new]
    exact Nat.zero_le _
  rw [if_neg new, levelMass_digit hb z ha hy]
  apply Nat.mul_le_mul_left
  by_cases old : Good b v y
  · have near : y < b*(b-1)*(p-v) :=
      Nat.lt_of_not_ge (fun h => new (old.prefix hb ha hy h))
    rw [if_pos old, if_pos near, Nat.zero_add]
    exact levelMass_le hb hz hy
  · rw [if_neg old]
    exact Nat.le_add_right _ _

theorem loss_step (hb : 2 ≤ b) (hz : z.Valid) (v p : Nat) :
    lostMass z b v (p+1) ≤ geom z b *
      (lostMass z b v p + b*(b-1)*(p-v) * (z.q^(b-1))^p) := by
  let extra := fun y => if y < b*(b-1)*(p-v) then (z.q^(b-1))^p else 0
  rw [lostMass, Nat.pow_succ', sumLevels_blocks, ← before_all z b,
      ← sumLevels_digit hz (Nat.le_refl b), ← sumLevels_mul_right]
  apply sumLevels_le
  intro a ha
  calc
    _ ≤ sumLevels (fun y => digit z b a * (lostWeight z b v p y + extra y)) (b^p) :=
      sumLevels_le (fun _ hy => lost_weight_prefix hb hz ha hy v)
    _ ≤ _ := by
      rw [sumLevels_mul, sumLevels_plus]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_initial_le _ _ _) _)

/- Write a=2*b-1, e=a-2 and c=b*(b-1). The remaining geometric tail
at depth v+n, after clearing e², has factor c*a*(n*e+2). -/
private theorem tail_split {a e : Nat} (ha : a = e+2) (c n : Nat) :
    c*a*(n*e+2) = e^2*(c*n) + 2*(c*((n+1)*e+2)) := by
  have he : a*(n*e+2) = e^2*n + 2*((n+1)*e+2) := by
    rw [ha, Nat.add_mul, Nat.mul_add e, Nat.succ_mul n e, Nat.pow_two]
    simp only [Nat.mul_add]
    ac_rfl
  rw [Nat.mul_assoc c a, he, Nat.mul_add c]
  ac_rfl

private theorem tail_step {a e Q G c n t U W : Nat}
    (ha : a = e+2) (heavy : a*Q ≤ 2*G) (step : W ≤ G*(U + c*n*Q^t)) :
    e^2 * W + c*a*((n+1)*e+2)*Q^(t+1) ≤ G*(e^2 * U + c*a*(n*e+2)*Q^t) := by
  have next : c*a*((n+1)*e+2)*Q^(t+1) ≤ G*(2*(c*((n+1)*e+2))*Q^t) := by
    calc
      _ = a*Q * (c*((n+1)*e+2)*Q^t) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 2*G * (c*((n+1)*e+2)*Q^t) := Nat.mul_le_mul_right _ heavy
      _ = _ := by ac_rfl
  have h := Nat.add_le_add (Nat.mul_le_mul_left (e^2) step) next
  rw [Nat.mul_left_comm (e^2) G, ← Nat.mul_add, Nat.mul_add (e^2),
      ← Nat.mul_assoc (e^2) (c*n), Nat.add_assoc, ← Nat.add_mul, ← tail_split ha] at h
  exact h

private theorem first_two {a Q G : Nat} (ha : 2 ≤ a) (heavy : a*Q ≤ 2*G) (hv : 2 ≤ v) :
    a*a*Q^v ≤ 4*G^v := by
  have hQ : Q ≤ G := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right Q ha) heavy) (by decide)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hv
  calc
    _ = (a*Q)*(a*Q)*Q^n := by rw [Nat.pow_add, Nat.pow_two]; ac_rfl
    _ ≤ (2*G)*(2*G)*G^n := Nat.mul_le_mul (Nat.mul_le_mul heavy heavy) (Nat.pow_le_pow_left hQ n)
    _ = _ := by rw [Nat.pow_add, Nat.pow_two, show 4 = 2*2 by decide]; ac_rfl

private theorem geometric {a e Q G c : Nat} (loss : Nat → Nat)
    (ha : a = e+2) (heavy : a*Q ≤ 2*G) (hv : 2 ≤ v) (init : loss v = 0)
    (step : ∀ n, loss (v+n+1) ≤ G * (loss (v+n) + c*n*Q^(v+n))) (n : Nat) :
    a * (e^2*loss (v+n) + c*a*(n*e+2)*Q^(v+n)) ≤ 8*c*G^(v+n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, init, Nat.mul_zero, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
    calc
      _ = 2*c*(a*a*Q^v) := by ac_rfl
      _ ≤ 2*c*(4*G^v) := Nat.mul_le_mul_left _ (first_two (by omega) heavy hv)
      _ = _ := by rw [show 8 = 2*4 by decide]; ac_rfl
  | succ n ih =>
    rw [← Nat.add_assoc v n, Nat.pow_succ G]
    apply Nat.le_trans (Nat.mul_le_mul_left a (tail_step ha heavy (step n)))
    rw [Nat.mul_left_comm a G, ← Nat.mul_assoc (8*c), Nat.mul_comm _ G]
    exact Nat.mul_le_mul_left G ih

/-- Clearing the denominators in (5) gives this bound at every finite depth. -/
theorem lost_mass_bound (hb : 2 ≤ b) (hz : z.Valid)
    (heavy : (2*b-1)*z.q^(b-1) ≤ 2*geom z b) (hv : 2 ≤ v) (p : Nat) :
    (2*b-1)*(2*b-3)^2 * lostMass z b v p ≤ 8*b*(b-1) * (geom z b)^p := by
  by_cases small : p ≤ v
  · rw [zero_loss hb small, Nat.mul_zero]
    exact Nat.zero_le _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (by omega : v ≤ p)
  have step (k : Nat) : lostMass z b v (v+k+1) ≤ geom z b *
      (lostMass z b v (v+k) + b*(b-1)*k * (z.q^(b-1))^(v+k)) := by
    simpa only [Nat.add_sub_cancel_left] using loss_step hb hz v (v+k)
  have bound := geometric (lostMass z b v) (by omega : 2*b-1 = 2*b-3+2)
    heavy hv (zero_loss hb (Nat.le_refl _)) step n
  rw [Nat.mul_assoc (2*b-1), Nat.mul_assoc 8 b]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) bound

/- Comparing the two factors 2*b-3 to b and b-1 separately avoids a
cubic expansion. Both linear inequalities are sharp at eleven. -/
theorem eighth_margin (hb : 11 ≤ b) : 64*b*(b-1) < (2*b-1)*(2*b-3)^2 := by
  have hp := Nat.mul_pos (by omega : 0 < b) (by omega : 0 < b-1)
  have h : 361*(b*(b-1)) ≤ 110*(2*b-3)^2 := by
    calc
      _ = (19*b)*(19*(b-1)) := by rw [show 361 = 19*19 by decide]; ac_rfl
      _ ≤ (11*(2*b-3))*(10*(2*b-3)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by rw [show 110 = 11*10 by decide, Nat.pow_two]; ac_rfl
  have hle := Nat.mul_le_mul_right ((2*b-3)^2) (by omega : 21 ≤ 2*b-1)
  rw [Nat.mul_assoc 64 b]
  omega

theorem good_mass_strict (hb : 11 ≤ b) (hz : z.Valid)
    (heavy : (2*b-1)*z.q^(b-1) ≤ 2*geom z b) (hv : 2 ≤ v) (p : Nat) :
    7*(geom z b)^p < 8*keptMass z b v p := by
  have hb2 : 2 ≤ b := by omega
  have h := Nat.mul_le_mul_left 8 (lost_mass_bound hb2 hz heavy hv p)
  have h8 : 8 * lostMass z b v p < (geom z b)^p := by
    apply Nat.lt_of_mul_lt_mul_left (a := (2*b-1)*(2*b-3)^2)
    rw [Nat.mul_left_comm _ 8]
    apply Nat.lt_of_le_of_lt h
    rw [← Nat.mul_assoc, ← Nat.mul_assoc 8 (8*b), ← Nat.mul_assoc 8 8]
    exact Nat.mul_lt_mul_of_pos_right (eighth_margin hb) (Nat.pow_pos (geom_pos hz (by omega)))
  have := partition hb2 hz v p
  omega

/-- At least seven eighths of the full mass is retained. -/
theorem good_mass_lower (hb : 11 ≤ b) (hz : z.Valid)
    (heavy : (2*b-1)*z.q^(b-1) ≤ 2*geom z b) (hv : 2 ≤ v) (p : Nat) :
    7*(geom z b)^p ≤ 8*keptMass z b v p :=
  Nat.le_of_lt (good_mass_strict hb hz heavy hv p)

end Classification.General.FastGood
