import Classification.General.LevelMass

/-!
LinearComparison §1, formulas (4) and (5). Bound the mass of exceptional
levels one digit at a time. The remaining terms in the geometric estimate
are carried through the induction, so all inequalities are over Nat.
-/

namespace Classification.General.Mass

variable {b K p x y : Nat} {z : Weight}

/-- The condition is vacuous at zero. When charging positive steps the
initial segment, including zero, is accounted for separately. -/
def GoodLevel (b K y : Nat) : Prop :=
  ∀ x : Nat, x < y → 2 * digits b x ≤ 2 * digits b y + 2 * ((b-1)*K) + (y-x)

instance (b K y : Nat) : Decidable (GoodLevel b K y) := by
  unfold GoodLevel
  infer_instance

def goodWeight (z : Weight) (b K p y : Nat) :=
  if GoodLevel b K y then levelMass z b p y else 0

def badWeight (z : Weight) (b K p y : Nat) :=
  if GoodLevel b K y then 0 else levelMass z b p y

def goodMass (z : Weight) (b K p : Nat) := sumLevels (goodWeight z b K p) (b^p)

def badMass (z : Weight) (b K p : Nat) := sumLevels (badWeight z b K p) (b^p)

theorem good_add_bad (hb : 2 ≤ b) (hz : z.Valid) (K p : Nat) :
    goodMass z b K p + badMass z b K p = (geom z b)^p := by
  rw [goodMass, badMass, ← sumLevels_plus, ← levelMass_total hb hz]
  apply sumLevels_congr
  intro y _
  unfold goodWeight badWeight
  split <;> simp

theorem good_short (hb : 2 ≤ b) (hp : p ≤ K) (hy : y < b^p) : GoodLevel b K y := by
  intro x hx
  have hd := digits_power_bound hb (Nat.lt_trans hx hy)
  have hle := Nat.mul_le_mul_left (b-1) hp
  omega

theorem badMass_zero (hb : 2 ≤ b) (hp : p ≤ K) : badMass z b K p = 0 := by
  have h : badMass z b K p = sumLevels (fun _ => 0) (b^p) :=
    sumLevels_congr (fun _ hy => if_pos (good_short hb hp hy))
  rw [h, sumLevels_const, Nat.mul_zero]

/-- After prefixing one digit, a new failure is possible only in the first
2*(b-1)*p positions of the block. A smaller leading digit of x makes the
digit-sum advantage at most (b-1)*p - 1. -/
theorem GoodLevel.prefix (good : GoodLevel b K y) (hb : 2 ≤ b)
    {a : Nat} (ha : a < b) (hy : y < b^p) (far : 2*((b-1)*p) ≤ y) :
    GoodLevel b K (a*b^p+y) := by
  intro x hx
  rw [digits_prefix hb a p y hy, digits_small hb a ha]
  by_cases same : a*b^p ≤ x
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le same
    have hu : u < y := by omega
    have hg := good u hu
    rw [digits_prefix hb a p u (Nat.lt_trans hu hy), digits_small hb a ha]
    omega
  · have hp : 0 < b^p := Nat.pow_pos (by omega)
    have hq : x / b^p < a := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have hr := Nat.mod_lt x hp
    have hd := digits_prefix hb (x / b^p) p _ hr
    rw [Nat.mul_comm (x / b^p), Nat.div_add_mod, digits_small hb _ (Nat.lt_trans hq ha)] at hd
    have hcap := digits_power_bound hb hr
    omega

private theorem sum_initial_le (n k c : Nat) :
    sumLevels (fun i => if i < k then c else 0) n ≤ k * c := by
  suffices sumLevels (fun i => if i < k then c else 0) n = min n k * c by
    rw [this]
    exact Nat.mul_le_mul_right c (Nat.min_le_right _ _)
  induction n with
  | zero => simp [sumLevels]
  | succ n ih =>
    rw [sumLevels, ih]
    by_cases h : n < k
    · rw [if_pos h, Nat.min_eq_left (Nat.le_of_lt h), Nat.min_eq_left h, Nat.succ_mul]
    · rw [if_neg h, Nat.add_zero, Nat.min_eq_right (by omega : k ≤ n),
          Nat.min_eq_right (by omega : k ≤ n+1)]

private theorem badWeight_prefix (hb : 2 ≤ b) (hz : z.Valid) {a : Nat} (ha : a < b)
    (hy : y < b^p) (K : Nat) :
    badWeight z b K (p+1) (a*b^p+y) ≤ digit z b a *
      (badWeight z b K p y + if y < 2*((b-1)*p) then (z.q^(b-1))^p else 0) := by
  unfold badWeight
  by_cases new : GoodLevel b K (a*b^p+y)
  · rw [if_pos new]
    exact Nat.zero_le _
  rw [if_neg new, levelMass_digit hb z ha hy]
  apply Nat.mul_le_mul_left
  by_cases old : GoodLevel b K y
  · have hnear : y < 2*((b-1)*p) :=
      Nat.lt_of_not_ge (fun far => new (old.prefix hb ha hy far))
    rw [if_pos old, if_pos hnear, Nat.zero_add]
    exact levelMass_le hb hz hy
  · rw [if_neg old]
    exact Nat.le_add_right _ _

/-- A p-digit error is replicated with its exact leading-digit weight.
The only extra term comes from the short initial part of each block. -/
theorem badMass_step (hb : 2 ≤ b) (hz : z.Valid) (K p : Nat) :
    badMass z b K (p+1) ≤ geom z b *
      (badMass z b K p + 2*((b-1)*p) * (z.q^(b-1))^p) := by
  let extra := fun i => if i < 2*((b-1)*p) then (z.q^(b-1))^p else 0
  rw [badMass, Nat.pow_succ', sumLevels_blocks, ← before_all z b,
      ← sumLevels_digit hz (Nat.le_refl b), ← sumLevels_mul_right]
  apply sumLevels_le
  intro a ha
  calc
    _ ≤ sumLevels (fun y => digit z b a * (badWeight z b K p y + extra y)) (b^p) :=
      sumLevels_le (fun _ hy => badWeight_prefix hb hz ha hy K)
    _ ≤ _ := by
      rw [sumLevels_mul, sumLevels_plus]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_initial_le _ _ _) _)

/- Multiplying the remaining geometric tail by the one-digit total pays
for the new carry term and for the next, smaller tail. -/
private def tailFactor (b p : Nat) := 4 * ((b-1)*(p+1))

private theorem badMass_with_tail (hb : 2 ≤ b) (hz : z.Valid)
    (hgeom : 2 * z.q^(b-1) ≤ geom z b) (K p : Nat) :
    badMass z b K (p+1) + tailFactor b (p+1) * (z.q^(b-1))^(p+1) ≤
      geom z b * (badMass z b K p + tailFactor b p * (z.q^(b-1))^p) := by
  let c := 2 * ((b-1)*(p+2))
  have hnext : tailFactor b (p+1) = 2*c := by
    unfold tailFactor c
    rw [show p+1+1 = p+2 by omega]
    omega
  have hsum : 2*((b-1)*p) + c = tailFactor b p := by
    unfold c tailFactor
    rw [Nat.mul_add (b-1) p 2, Nat.mul_succ (b-1) p]
    omega
  have htail : tailFactor b (p+1) * (z.q^(b-1))^(p+1) ≤
      geom z b * (c * (z.q^(b-1))^p) := by
    calc
      _ = (2 * z.q^(b-1)) * (c * (z.q^(b-1))^p) := by
        rw [hnext, Nat.pow_succ]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hgeom
  have h := Nat.add_le_add (badMass_step hb hz K p) htail
  rw [← Nat.mul_add, Nat.add_assoc, ← Nat.add_mul, hsum] at h
  exact h

/-- Uniform finite-depth form of the geometric estimate (5). -/
theorem bad_mass_bound (hb : 2 ≤ b) (hz : z.Valid)
    (hgeom : 2 * z.q^(b-1) ≤ geom z b) (K p : Nat) :
    2^K * badMass z b K p ≤ 4*((b-1)*(K+1)) * (geom z b)^p := by
  have bound (n : Nat) :
      2^K * (badMass z b K (K+n) + tailFactor b (K+n) * (z.q^(b-1))^(K+n)) ≤
        tailFactor b K * (geom z b)^(K+n) := by
    induction n with
    | zero =>
      rw [Nat.add_zero, badMass_zero hb (Nat.le_refl _), Nat.zero_add,
          Nat.mul_left_comm, ← Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgeom K)
    | succ n ih =>
      rw [← Nat.add_assoc, Nat.pow_succ (geom z b)]
      apply Nat.le_trans (Nat.mul_le_mul_left (2^K) (badMass_with_tail hb hz hgeom K (K+n)))
      rw [Nat.mul_left_comm, ← Nat.mul_assoc (tailFactor b K), Nat.mul_comm _ (geom z b)]
      exact Nat.mul_le_mul_left _ ih
  by_cases h : K ≤ p
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (bound n)
  · rw [badMass_zero hb (by omega), Nat.mul_zero]
    exact Nat.zero_le _

/-- At least three quarters of the weight is on good levels, uniformly
in the number of digits. -/
theorem good_mass_lower (hb : 2 ≤ b) (hz : z.Valid)
    (hgeom : 2 * z.q^(b-1) ≤ geom z b) (hK : 16*(b-1)*(K+1) ≤ 2^K) (p : Nat) :
    3 * (geom z b)^p ≤ 4 * goodMass z b K p := by
  have h := Nat.mul_le_mul_left 4 (bad_mass_bound hb hz hgeom K p)
  have hk : 4 * (4*((b-1)*(K+1))) ≤ 2^K := by rw [Nat.mul_assoc 16] at hK; omega
  have hbad : 4 * badMass z b K p ≤ (geom z b)^p := by
    apply Nat.le_of_mul_le_mul_left (c := 2^K) _ (Nat.pow_pos (by decide))
    rw [Nat.mul_left_comm 4 (2^K), ← Nat.mul_assoc 4 _ ((geom z b)^p)] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ hk)
  have ht := good_add_bad hb hz K p
  omega

/-- A sufficient finite cutoff exists for every base. -/
theorem good_cutoff (b : Nat) : ∃ K : Nat, 16*(b-1)*(K+1) ≤ 2^K := by
  let c := 16*(b-1)
  let s := c+c
  refine ⟨s+s, ?_⟩
  rw [Nat.pow_add]
  have hp : s+1 ≤ 2^s := pow_grows (by decide) s
  apply Nat.le_trans _ (Nat.mul_le_mul hp hp)
  change c*(s+s+1) ≤ (s+1)*(s+1)
  have hss : s*s = c*s + c*s := by unfold s; rw [Nat.add_mul]
  rw [Nat.mul_succ c, Nat.mul_add, Nat.succ_mul, Nat.mul_succ]
  omega

end Classification.General.Mass
