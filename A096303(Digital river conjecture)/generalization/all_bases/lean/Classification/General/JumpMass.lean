import Classification.General.GoodLevels

/-!
The charge for a whole positive step in LinearComparison §1. Every good
level in a jump of length g gains at least floor(g/2) powers of the weight
relative to the clock, apart from the fixed coefficient and carry costs.
-/

namespace Classification.General.Mass

variable {z : Weight} {b K p r t x y v a H : Nat}

/-- Use the same common denominator after adding i factors of n and j of q. -/
theorem scaled_pad (z : Weight) {P x : Nat} (hx : x ≤ P) (i j : Nat) :
    scaled z (P+i+j) (x+i) = z.n^i * z.q^j * scaled z P x := by
  unfold scaled
  rw [show P+i+j-(x+i) = P-x+j by omega, Nat.pow_add, Nat.pow_add]
  ac_rfl

private theorem mul_power_bound (hz : z.Valid) (k : Nat) :
    (k+1) * z.n^k ≤ z.q^(k+1) := by
  induction k with
  | zero => simpa using hz.qpos
  | succ k ih =>
    have hn := Nat.pow_le_pow_left (Nat.le_of_lt hz.2) (k+1)
    calc
      _ = (k+1)*z.n^k*z.n + z.n^(k+1) := by
        rw [Nat.succ_mul (k+1), Nat.mul_assoc, ← Nat.pow_succ]
      _ ≤ z.q^(k+1) * z.n + z.q^(k+1) := Nat.add_le_add (Nat.mul_le_mul_right _ ih) hn
      _ = z.q^(k+1) * (z.n+1) := (Nat.mul_succ _ _).symm
      _ ≤ z.q^(k+1) * z.q := Nat.mul_le_mul_left _ hz.2
      _ = _ := (Nat.pow_succ _ _).symm

theorem gap_power_bound (hz : z.Valid) (g : Nat) :
    g * z.n^(g/2) ≤ 2 * z.q * z.q^(g/2) := by
  calc
    _ ≤ 2 * (g/2+1) * z.n^(g/2) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 * z.q^(g/2+1) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (mul_power_bound hz _)
    _ = _ := by rw [Nat.pow_succ', Nat.mul_assoc]

/-- A discrete version of the bounded factor g times z^(g/2). -/
theorem scaled_charge (hz : z.Valid) {P X Y c g : Nat}
    (hY : Y ≤ P) (hX : X ≤ P) (h : X + g/2 ≤ Y + c) :
    g * (z.n^c * scaled z P Y) ≤ 2 * z.q * z.q^c * scaled z P X := by
  have hle := scaled_antitone hz h (by omega : Y+c ≤ P+c+g/2)
  have he : scaled z (P+c+g/2) (X+g/2) = z.n^(g/2) * z.q^c * scaled z P X := by
    rw [show P+c+g/2 = P+g/2+c by omega, scaled_pad z hX]
  rw [scaled_pad z hY, he] at hle
  apply Nat.le_of_mul_le_mul_left (c := z.q^(g/2)) _ (Nat.pow_pos hz.qpos)
  calc
    _ = g * (z.n^c * z.q^(g/2) * scaled z P Y) := by ac_rfl
    _ ≤ g * (z.n^(g/2) * z.q^c * scaled z P X) := Nat.mul_le_mul_left g hle
    _ = g * z.n^(g/2) * (z.q^c * scaled z P X) := by ac_rfl
    _ ≤ 2 * z.q * z.q^(g/2) * (z.q^c * scaled z P X) :=
      Nat.mul_le_mul_right _ (gap_power_bound hz g)
    _ = _ := by ac_rfl

/-- Ignore levels outside the chosen initial block. This permits a step
to pass its upper boundary by any amount. -/
def activeLevel (z : Weight) (b K p y : Nat) :=
  if y < b^p then goodWeight z b K p y else 0

def potential (z : Weight) (b K p x : Nat) :=
  sumLevels (activeLevel z b K p) (x+1)

theorem potential_mono (z : Weight) (b K p : Nat) (h : x ≤ y) :
    potential z b K p x ≤ potential z b K p y :=
  sumLevels_mono _ (Nat.succ_le_succ h)

theorem potential_lower (z : Weight) (b K : Nat) (h : b^p ≤ x+1) :
    goodMass z b K p ≤ potential z b K p x := by
  have he : goodMass z b K p = sumLevels (activeLevel z b K p) (b^p) :=
    sumLevels_congr (fun _ hy => (if_pos hy).symm)
  rw [he]
  exact sumLevels_mono _ h

theorem potential_upper (z : Weight) (b K p x : Nat) :
    potential z b K p x ≤ sumLevels (levelMass z b p) (x+1) := by
  apply sumLevels_le
  intro y _
  unfold activeLevel goodWeight
  split
  · split <;> omega
  · omega

private theorem individual_charge (hb : 2 ≤ b) (hz : z.Valid) (ht : t < b^p)
    (jump : v + digits b t ≤ x + digits b x + a) (hx : x < y) (hy : y ≤ v) (K : Nat) :
    (v-x) * (z.n^((b-1)*K+a) * activeLevel z b K p y) ≤
      2*z.q*z.q^((b-1)*K+a) * levelMass z b p t := by
  by_cases hinside : y < b^p
  · by_cases hgood : GoodLevel b K y
    · rw [activeLevel, if_pos hinside, goodWeight, if_pos hgood]
      apply scaled_charge hz (digits_power_bound hb hinside) (digits_power_bound hb ht)
      have := hgood x hx
      omega
    · simp [activeLevel, goodWeight, hgood]
  · simp [activeLevel, hinside]

/-- A single clock accounts for all good levels passed by the step. The
factor is 2*q*(q/n)^((b-1)*K+a) after cancelling the common denominator. -/
theorem jump_charge (hb : 2 ≤ b) (hz : z.Valid) (ht : t < b^p)
    (jump : v + digits b t ≤ x + digits b x + a) (K : Nat) :
    z.n^((b-1)*K+a) * potential z b K p v ≤
      z.n^((b-1)*K+a) * potential z b K p x +
      2*z.q*z.q^((b-1)*K+a) * levelMass z b p t := by
  by_cases hle : v ≤ x
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (potential_mono z b K p hle))
      (Nat.le_add_right _ _)
  let c := (b-1)*K+a
  let g := v-x
  let f := fun i => activeLevel z b K p (x+1+i)
  let price := 2*z.q*z.q^c * levelMass z b p t
  have hpos : 0 < g := by unfold g; omega
  have hsum : sumLevels (fun i => g * (z.n^c * f i)) g ≤
      sumLevels (fun _ => price) g := by
    apply sumLevels_le
    intro i hi
    exact individual_charge hb hz ht jump (by omega : x < x+1+i)
      (by unfold g at hi; omega) K
  rw [sumLevels_mul, sumLevels_mul, sumLevels_const] at hsum
  have hbound := Nat.le_of_mul_le_mul_left hsum hpos
  rw [potential, show v+1 = x+1+g by unfold g; omega, sumLevels_split, Nat.mul_add]
  exact Nat.add_le_add_left hbound _

/-- This upper comparison allows an arbitrary fresh entry up to H.
When continuing one may even use a smaller input u than the current bound. -/
def ComparisonStep (b H : Nat) (a : Int) (t x y : Nat) : Prop :=
  y ≤ H ∨ ∃ u ≤ x, (y : Int) + ↑(digits b t) ≤ ↑u + ↑(digits b u) + a

theorem digits_mod_power_le (hb : 2 ≤ b) (t r : Nat) :
    digits b (t % b^r) ≤ digits b t := by
  have hs := digits_prefix hb (t / b^r) r _ (Nat.mod_lt t (Nat.pow_pos (by omega)))
  rw [Nat.mul_comm (t / b^r), Nat.div_add_mod] at hs
  omega

/-- Replace each clock by its low r digits, which only increases the
available budget. No upper bound on the actual starting clock is needed. -/
theorem path_charge (hb : 2 ≤ b) (hz : z.Valid) {A : Int} {n : Nat}
    (clock x : Nat → Nat) (hr : r ≤ p) (start : x 0 ≤ H)
    (steps : ∀ i, i < n → ComparisonStep b H A (clock i) (x i) (x (i+1))) (K : Nat) :
    z.n^((b-1)*K+A.toNat) * potential z b K p (x n) ≤
      z.n^((b-1)*K+A.toNat) * potential z b K p H +
      2*z.q*z.q^((b-1)*K+A.toNat) *
        sumLevels (fun i => levelMass z b p (clock i % b^r)) n := by
  induction n with
  | zero =>
    exact Nat.le_trans (Nat.mul_le_mul_left _ (potential_mono z b K p start))
      (Nat.le_add_right _ _)
  | succ n ih =>
    rcases steps n (Nat.lt_succ_self n) with fresh | ⟨u, hu, hstep⟩
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (potential_mono z b K p fresh))
        (Nat.le_add_right _ _)
    have hcost := digits_mod_power_le hb (clock n) r
    have ht : clock n % b^r < b^p := Nat.lt_of_lt_of_le
      (Nat.mod_lt _ (Nat.pow_pos (by omega))) (Nat.pow_le_pow_right (by omega) hr)
    have hjump := jump_charge hb hz ht
      (by omega : x (n+1) + digits b (clock n % b^r) ≤ u + digits b u + A.toNat) K
    have hprev := Nat.le_trans
      (Nat.mul_le_mul_left _ (potential_mono z b K p hu)) (ih fun i hi => steps i (by omega))
    rw [sumLevels, Nat.mul_add, ← Nat.add_assoc]
    exact Nat.le_trans hjump (Nat.add_le_add_right hprev _)

end Classification.General.Mass
