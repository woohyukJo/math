import Classification.General.JumpMass
import Classification.General.PrefixWindow

/-!
LinearComparison §1 for unit stride and fixed signed coefficient. The
clock values may occur in any order, provided they are distinct and lie
in an interval of n consecutive integers. Fresh inputs up to H are allowed.
-/

namespace Classification.General.Mass

variable {b K C r n m lo t H : Nat} {A : Int} {z : Weight} {clock x : Nat → Nat}

private theorem sumLevels_erase (f : Nat → Nat) (ht : t < m) :
    sumLevels (fun i => if i = t then 0 else f i) m + f t = sumLevels f m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [sumLevels, sumLevels]
    by_cases he : t = m
    · subst t
      have h0 : sumLevels (fun i => if i = m then 0 else f i) m = sumLevels f m :=
        sumLevels_congr (fun _ hi => if_neg (Nat.ne_of_lt hi))
      rw [h0, if_pos rfl, Nat.add_zero]
    · rw [if_neg (Ne.symm he)]
      have := ih (by omega)
      omega

/-- A sum along an injection costs at most the full target mass. -/
theorem sumLevels_injective (f : Nat → Nat)
    (bounded : ∀ i, i < n → clock i < m)
    (inj : ∀ i j, i < n → j < n → clock i = clock j → i = j) :
    sumLevels (fun i => f (clock i)) n ≤ sumLevels f m := by
  induction n generalizing f with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let g := fun i => if i = clock n then 0 else f i
    have hprev := ih g (fun i hi => bounded i (by omega))
      (fun i j hi hj => inj i j (by omega) (by omega))
    have heq : sumLevels (fun i => g (clock i)) n = sumLevels (fun i => f (clock i)) n := by
      apply sumLevels_congr
      intro i hi
      exact if_neg (fun he => Nat.ne_of_lt hi (inj i n (by omega) (by omega) he))
    rw [heq] at hprev
    rw [sumLevels, ← sumLevels_erase f (bounded n (by omega))]
    exact Nat.add_le_add_right hprev _

structure UnitClocks (clock : Nat → Nat) (lo n : Nat) : Prop where
  range : ∀ i, i < n → lo ≤ clock i ∧ clock i < lo + n
  unique : ∀ i j, i < n → j < n → clock i = clock j → i = j

theorem UnitClocks.forward (lo n : Nat) : UnitClocks (fun i => lo+i) lo n :=
  ⟨fun _ _ => by omega, fun _ _ _ _ _ => by omega⟩

theorem UnitClocks.reverse (lo n : Nat) : UnitClocks (fun i => lo+(n-1-i)) lo n :=
  ⟨fun _ _ => by omega, fun _ _ _ _ _ => by omega⟩

theorem UnitClocks.mod_injective (clocks : UnitClocks clock lo n) (hn : n ≤ m)
    (i j : Nat) (hi : i < n) (hj : j < n) (heq : clock i % m = clock j % m) : i = j := by
  apply clocks.unique i j hi hj
  have h1 := clocks.range i hi
  have h2 := clocks.range j hj
  have h3 := Nat.mod_add_div (clock i) m
  have h4 := Nat.mod_add_div (clock j) m
  by_cases lt : clock i / m < clock j / m
  · have := Nat.mul_le_mul_left m lt
    rw [Nat.mul_succ] at this
    omega
  by_cases gt : clock j / m < clock i / m
  · have := Nat.mul_le_mul_left m gt
    rw [Nat.mul_succ] at this
    omega
  rw [show clock i / m = clock j / m by omega] at h3
  omega

/-- The mass of the first b^r levels with C more places of precision. -/
theorem first_block_mass (hb : 2 ≤ b) (hz : z.Valid) (r C : Nat) :
    sumLevels (levelMass z b (r+C)) (b^r) = (geom z b)^r * (z.q^(b-1))^C := by
  rw [← levelMass_total hb hz, ← sumLevels_mul_right]
  exact sumLevels_congr (fun _ hi => levelMass_scale hb z hi C)

theorem UnitClocks.mass (clocks : UnitClocks clock lo n)
    (hb : 2 ≤ b) (hz : z.Valid) (hn : n ≤ b^r) (C : Nat) :
    sumLevels (fun i => levelMass z b (r+C) (clock i % b^r)) n ≤
      (geom z b)^r * (z.q^(b-1))^C := by
  rw [← first_block_mass hb hz]
  exact sumLevels_injective (clock := fun i => clock i % b^r) _
    (fun _ _ => Nat.mod_lt _ (Nat.pow_pos (by omega))) (clocks.mod_injective hn)

/-- The exact tradeoff between the coefficient, the weight, and the number
of extra digits. The final growth factor is b^(C+1). -/
def ComparisonPrice (z : Weight) (b K C : Nat) (A : Int) : Prop :=
  let c := (b-1)*K + A.toNat
  4 * (z.n^c + 2*z.q*z.q^c) * (z.q^(b-1))^C <
    3 * z.n^c * (geom z b)^C

/-- Even the largest intermediate state is below the comparison scale. -/
theorem comparison_power_bound (hb : 2 ≤ b) (hz : z.Valid)
    (hgeom : 2 * z.q^(b-1) ≤ geom z b) (hK : 16*(b-1)*(K+1) ≤ 2^K)
    (price : ComparisonPrice z b K C A) (clocks : UnitClocks clock lo n)
    (hn : n ≤ b^r) (hH : H + 1 ≤ b^r) (start : x 0 ≤ H)
    (steps : ∀ i, i < n → ComparisonStep b H A (clock i) (x i) (x (i+1)))
    (ht : t ≤ n) : x t + 1 < b^(r+C) := by
  let c := (b-1)*K + A.toNat
  let U := z.n^c
  let V := 2*z.q*z.q^c
  let cap := (geom z b)^r * (z.q^(b-1))^C
  have initial : potential z b K (r+C) H ≤ cap := by
    exact Nat.le_trans (potential_upper _ _ _ _ _)
      (Nat.le_trans (sumLevels_mono _ hH) (Nat.le_of_eq (first_block_mass hb hz r C)))
  have costs : sumLevels (fun i => levelMass z b (r+C) (clock i % b^r)) t ≤ cap :=
    Nat.le_trans (sumLevels_mono _ ht) (clocks.mass hb hz hn C)
  have charge := path_charge hb hz clock x (Nat.le_add_right r C) start
    (fun i hi => steps i (Nat.lt_of_lt_of_le hi ht)) K
  have budget : U * potential z b K (r+C) (x t) ≤ (U+V) * cap := by
    rw [Nat.add_mul]
    exact Nat.le_trans charge
      (Nat.add_le_add (Nat.mul_le_mul_left _ initial) (Nat.mul_le_mul_left _ costs))
  apply Nat.lt_of_not_ge
  intro hit
  have lower := Nat.le_trans (good_mass_lower hb hz hgeom hK (r+C))
    (Nat.mul_le_mul_left 4 (potential_lower z b K hit))
  have forced : 3 * U * (geom z b)^(r+C) ≤ 4 * (U+V) * cap := by
    calc
      _ = U * (3 * (geom z b)^(r+C)) := by ac_rfl
      _ ≤ U * (4 * potential z b K (r+C) (x t)) := Nat.mul_le_mul_left _ lower
      _ = 4 * (U * potential z b K (r+C) (x t)) := by ac_rfl
      _ ≤ 4 * ((U+V) * cap) := Nat.mul_le_mul_left _ budget
      _ = _ := by rw [Nat.mul_assoc]
  apply Nat.not_lt_of_ge forced
  have strict := Nat.mul_lt_mul_of_pos_right price
    (Nat.pow_pos (geom_pos hz (by omega : 0 < b)) : 0 < (geom z b)^r)
  calc
    _ = 4 * (U+V) * (z.q^(b-1))^C * (geom z b)^r := by unfold cap; ac_rfl
    _ < 3 * U * (geom z b)^C * (geom z b)^r := strict
    _ = _ := by rw [Nat.pow_add]; ac_rfl

/-- Uniform linear bound for every prefix of an arbitrary ordering of n
consecutive clocks. No residue condition or monotonicity of x is needed. -/
theorem linear_comparison_of_price (hb : 2 ≤ b) (hz : z.Valid)
    (hgeom : 2 * z.q^(b-1) ≤ geom z b) (hK : 16*(b-1)*(K+1) ≤ 2^K)
    (price : ComparisonPrice z b K C A) (clocks : UnitClocks clock lo n)
    (start : x 0 ≤ H)
    (steps : ∀ i, i < n → ComparisonStep b H A (clock i) (x i) (x (i+1)))
    (ht : t ≤ n) : x t ≤ b^(C+1)*(H+n) := by
  by_cases zro : H+n = 0
  · rw [show t = 0 by omega, zro, Nat.mul_zero]
    omega
  obtain ⟨p, _, hl, hu⟩ := scaled_power_window hb Nat.zero_lt_one
    (by rw [Nat.one_mul, Nat.pow_zero]; omega : 1*b^0 ≤ H+n)
  rw [Nat.one_mul] at hl hu
  have h := comparison_power_bound hb hz hgeom hK price clocks
    (by omega : n ≤ b^(p+1)) (by omega) start steps ht
  have hmul := Nat.mul_le_mul_left (b^(C+1)) hl
  rw [← Nat.pow_add, show C+1+p = p+1+C by omega] at hmul
  omega

/-- A simpler sufficient price comparison when L ≥ 2. -/
theorem comparison_price_of_double (hz : z.Valid) (hgeom : 2 * z.q^(b-1) ≤ geom z b)
    (cheap : let c := (b-1)*K + A.toNat
             4 * (z.n^c + 2*z.q*z.q^c) < 3 * z.n^c * 2^C) :
    ComparisonPrice z b K C A := by
  let c := (b-1)*K + A.toNat
  have h := Nat.mul_lt_mul_of_pos_right cheap
    (Nat.pow_pos (Nat.pow_pos hz.qpos) : 0 < (z.q^(b-1))^C)
  have hbound := Nat.pow_le_pow_left hgeom C
  rw [Nat.mul_pow] at hbound
  unfold ComparisonPrice
  apply Nat.lt_of_lt_of_le h
  rw [Nat.mul_assoc (3 * z.n^c)]
  exact Nat.mul_le_mul_left _ hbound

theorem exists_comparison_price (hz : z.Valid) (hgeom : 2 * z.q^(b-1) ≤ geom z b)
    (K : Nat) (A : Int) : ∃ C : Nat, ComparisonPrice z b K C A := by
  let c := (b-1)*K + A.toNat
  let C := 4 * (z.n^c + 2*z.q*z.q^c)
  refine ⟨C, comparison_price_of_double hz hgeom ?_⟩
  have hp : 0 < 3 * z.n^c := Nat.mul_pos (by decide) (Nat.pow_pos hz.1)
  exact Nat.lt_of_lt_of_le (pow_grows (by decide : 2 ≤ 2) C) (Nat.le_mul_of_pos_left _ hp)

/-- At base three the one-digit sum is 19/9. Extra digits only increase it. -/
def twoThirds : Weight := ⟨2, 3⟩

theorem twoThirds_valid : twoThirds.Valid := by decide

theorem twoThirds_heavy (hb : 3 ≤ b) : 2 * twoThirds.q^(b-1) ≤ geom twoThirds b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 3+n-1 = 2+n by omega]
  clear hb
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.add_succ 2 n, Nat.add_succ 3 n, Nat.pow_succ', geom_succ twoThirds_valid,
        Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_add_right _ _)

theorem twoThirds_price (hb : 3 ≤ b) (K : Nat) (A : Int) :
    ComparisonPrice twoThirds b K ((b-1)*K + A.toNat + 4) A := by
  apply comparison_price_of_double twoThirds_valid (twoThirds_heavy hb)
  let c := (b-1)*K + A.toNat
  change 4 * (2^c + 2*3*3^c) < 3 * 2^c * 2^(c+4)
  have hp : 0 < 2^c := Nat.pow_pos (by decide)
  have h2 := Nat.le_mul_of_pos_left (2^c) hp
  have h3 : 3^c ≤ 2^c * 2^c := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have heq : 3 * 2^c * 2^(c+4) = 48 * (2^c * 2^c) := by
    rw [Nat.pow_add 2 c 4, show (2:Nat)^4 = 16 by decide, show (48:Nat) = 3*16 by decide]
    ac_rfl
  rw [heq]
  omega

/-- An explicit choice of the constant for any K passing the carry test. -/
theorem linear_comparison (hb : 3 ≤ b) (hK : 16*(b-1)*(K+1) ≤ 2^K)
    (clocks : UnitClocks clock lo n) (start : x 0 ≤ H)
    (steps : ∀ i, i < n → ComparisonStep b H A (clock i) (x i) (x (i+1)))
    (ht : t ≤ n) : x t ≤ b^((b-1)*K + A.toNat + 5) * (H+n) :=
  linear_comparison_of_price (by omega) twoThirds_valid (twoThirds_heavy hb)
    hK (twoThirds_price hb K A) clocks start steps ht

/-- Unit stride, fixed coefficient, arbitrary order and arbitrary restarts.
The bound is independent of the first clock, the order, the starting
height and the length except through the final factor H + n. -/
theorem unit_stride_linear (hb : 3 ≤ b) (A : Int) :
    ∃ C : Nat, ∀ (H n lo : Nat) (clock x : Nat → Nat),
      UnitClocks clock lo n → x 0 ≤ H →
      (∀ i, i < n → ComparisonStep b H A (clock i) (x i) (x (i+1))) →
      ∀ t, t ≤ n → x t ≤ C * (H+n) := by
  obtain ⟨K, hK⟩ := good_cutoff b
  exact ⟨b^((b-1)*K + A.toNat + 5), fun _ _ _ _ _ hc start steps _ ht =>
    linear_comparison hb hK hc start steps ht⟩

/-- Forward comparison (1), with a fresh entry up to H at any step. -/
theorem linear_forward (hb : 3 ≤ b) (A : Int) :
    ∃ C : Nat, ∀ (H n lo : Nat) (x : Nat → Nat), x 0 ≤ H →
      (∀ i, i < n → x (i+1) ≤ H ∨
        (x (i+1) : Int) + ↑(digits b (lo+i)) ≤ ↑(x i) + ↑(digits b (x i)) + A) →
      ∀ t, t ≤ n → x t ≤ C * (H+n) := by
  obtain ⟨C, bound⟩ := unit_stride_linear hb A
  refine ⟨C, ?_⟩
  intro H n lo x start steps
  apply bound H n lo _ x (UnitClocks.forward lo n) start
  intro i hi
  exact (steps i hi).imp_right fun h => ⟨x i, Nat.le_refl _, h⟩

/-- Reverse clocks, retaining the freedom to restart from a smaller input. -/
theorem linear_reverse (hb : 3 ≤ b) (A : Int) :
    ∃ C : Nat, ∀ (H n lo : Nat) (x : Nat → Nat), x 0 ≤ H →
      (∀ i, i < n → ComparisonStep b H A (lo+(n-1-i)) (x i) (x (i+1))) →
      ∀ t, t ≤ n → x t ≤ C * (H+n) := by
  obtain ⟨C, bound⟩ := unit_stride_linear hb A
  exact ⟨C, fun H n lo x => bound H n lo _ x (UnitClocks.reverse lo n)⟩

end Classification.General.Mass
