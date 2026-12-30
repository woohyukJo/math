import Classification.General.LinearComparison

/-!
A uniform form of LinearComparison §1 without real powers or logarithms.
For any chosen integer m > 0 the loss can grow as slowly as b^(a₊/m),
with a constant depending only on the base and m. This suffices for
summable high-coefficient tails at every fixed weight below one.
-/

namespace Classification.General.Mass

variable {b m n q K c : Nat} {z : Weight}

/-- When n=q-1, the identity q^k-n^k ≤ k*q^(k-1) gives this version
without a truncated exponent. -/
theorem power_difference (eq : q = n+1) (k : Nat) :
    q^k*q ≤ n^k*q + k*q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (q^k*q)*q := by rw [Nat.pow_succ]
      _ ≤ (n^k*q+k*q^k)*q := Nat.mul_le_mul_right _ ih
      _ = n^(k+1)*q + k*q^(k+1) + n^k*q := by
        rw [Nat.add_mul, Nat.pow_succ n, Nat.pow_succ q, ← Nat.mul_assoc k,
          show n^k*q*q = n^k*n*q + n^k*q by
            conv => lhs; arg 1; arg 2; rw [eq]
            rw [Nat.mul_succ, Nat.add_mul]]
        omega
      _ ≤ _ := by
        rw [Nat.succ_mul k]
        have h := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (by omega : n ≤ q) k)
        change n^k*q ≤ q^(k+1) at h
        omega

theorem power_block (eq : q = n+1) (size : 2*m ≤ q) : q^m ≤ n^m*2 := by
  have step := Nat.mul_le_mul_right (q^m) size
  rw [Nat.mul_assoc, Nat.mul_comm q] at step
  have := power_difference eq m
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < q)
  rw [Nat.mul_right_comm]
  omega

theorem power_groups (hz : z.Valid) (block : z.q^m ≤ z.n^m*2)
    {t : Nat} (cap : c ≤ m*t) : z.q^c ≤ z.n^c*2^t := by
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le cap
  have full := Nat.pow_le_pow_left block t
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, h, Nat.pow_add, Nat.pow_add] at full
  have pad := Nat.pow_le_pow_left (Nat.le_of_lt hz.2) k
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hz.1 : 0 < z.n^k)
  rw [Nat.mul_right_comm (z.n^c)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ pad) full

theorem heavy_of_neighbor (hb : 3 ≤ b) (eq : z.q = z.n+1) (hn : 2 ≤ z.n) :
    2*z.q^(b-1) ≤ geom z b := by
  have hz : z.Valid := ⟨by omega,by omega⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 3+t-1 = 2+t by omega]
  clear hb
  induction t with
  | zero =>
    have h : z.q ≤ z.n^2 := by
      have := Nat.mul_le_mul_right z.n hn
      rw [Nat.pow_two]
      omega
    have one : geom z 1 = 1 := by simp [geom, show z.q-z.n=1 by omega]
    rw [geom_succ hz 2,geom_succ hz 1,one,Nat.pow_one,Nat.mul_one,
      Nat.mul_add,Nat.pow_two z.q,
      show z.q*z.q = z.q*z.n + z.q by rw [Nat.mul_comm z.q z.n, ← Nat.succ_mul, show z.n.succ=z.q by omega]]
    omega
  | succ t ih =>
    rw [Nat.add_succ 2 t, Nat.add_succ 3 t, Nat.pow_succ', geom_succ hz, Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_add_right _ _)

/-- A power of two pays the change in price for each m additional
units of coefficient, at a suitable weight depending only on m. -/
theorem comparison_price_grouped (hb : 3 ≤ b) (hm : 0 < m)
    (eq : z.q = z.n+1) (hn : 2*m ≤ z.n)
    (K : Nat) (A : Int) :
    ComparisonPrice z b K ((b-1)*K + A.toNat/m + 1 + 4*(1+2*z.q)) A := by
  let c := (b-1)*K + A.toNat
  let t := (b-1)*K + A.toNat/m + 1
  let f := 4*(1+2*z.q)
  have hz : z.Valid := ⟨by omega,by omega⟩
  have enough : c ≤ m*t := by
    have div := Nat.div_add_mod A.toNat m
    have small := Nat.mod_lt A.toNat hm
    have := Nat.le_mul_of_pos_left ((b-1)*K) hm
    unfold t c
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  have grouped := power_groups hz (power_block eq (by omega : 2*m ≤ z.q)) enough
  apply comparison_price_of_double hz (heavy_of_neighbor hb eq (by omega))
  have cap : 4 * (z.n^c + 2*z.q*z.q^c) ≤ f * (z.n^c * 2^t) := by
    have first := Nat.le_mul_of_pos_right (z.n^c) (show 0 < 2^t from Nat.pow_pos (by decide))
    unfold f
    rw [Nat.mul_assoc 4 (1+_), Nat.add_mul, Nat.one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add first (Nat.mul_le_mul_left _ grouped))
  have pos : 0 < z.n^c * 2^t := Nat.mul_pos (Nat.pow_pos hz.1) (Nat.pow_pos (by decide))
  have lt := Nat.lt_of_le_of_lt cap (Nat.mul_lt_mul_of_pos_right
    (pow_grows (by decide : 2 ≤ 2) f) pos)
  change 4 * (z.n^c + 2*z.q*z.q^c) < 3 * z.n^c * 2^(t+f)
  rw [Nat.pow_add 2 t f, Nat.mul_assoc 3, ← Nat.mul_assoc (z.n^c)]
  rw [Nat.mul_comm (2^f)] at lt
  exact Nat.lt_of_lt_of_le lt (Nat.le_mul_of_pos_left _ (by decide))

/-- The constant is independent of the signed coefficient, entry,
duration, initial clock and order of the unit-stride list. -/
theorem coefficient_growth (hb : 3 ≤ b) (hm : 0 < m) :
    ∃ D : Nat, ∀ (A : Int) (H n lo : Nat) (clock x : Nat → Nat),
      UnitClocks clock lo n → x 0 ≤ H →
      (∀ i, i < n → ComparisonStep b H A (clock i) (x i) (x (i+1))) →
      ∀ t, t ≤ n → x t ≤ D*b^(A.toNat/m)*(H+n) := by
  obtain ⟨K,hK⟩ := good_cutoff b
  let z : Weight := ⟨2*m,2*m+1⟩
  let d := (b-1)*K+4*(1+2*z.q)+2
  have hz : z.Valid := by simp [Weight.Valid,z]; omega
  have large : 2*m ≤ z.n := Nat.le_refl _
  refine ⟨b^d,?_⟩
  intro A H n lo clock x clocks start steps t ht
  have price := comparison_price_grouped hb hm rfl large K A
  have bound := linear_comparison_of_price (by omega : 2 ≤ b) hz
    (heavy_of_neighbor hb rfl (by omega)) hK price clocks start steps ht
  rw [← Nat.pow_add, show d + A.toNat/m =
    (b-1)*K+A.toNat/m+1+4*(1+2*z.q)+1 by unfold d; omega]
  exact bound

/-- Pick the grouping length after the final weight is known. -/
theorem inverse_power (hz : z.Valid) (p : Nat) :
    p*z.n^p ≤ z.q^p*z.n := by
  have bound (u : Nat) : u*z.n^u + z.n^(u+1) ≤ z.q^u*z.n := by
    induction u with
    | zero => simp
    | succ u ih =>
      calc
        _ = (u*z.n^u+z.n^(u+1))*z.n + z.n^(u+1) := by
          rw [Nat.succ_mul u, Nat.add_mul, Nat.pow_succ z.n (u+1),
            Nat.mul_assoc u, ← Nat.pow_succ z.n u, Nat.succ_eq_add_one]
          omega
        _ ≤ (z.q^u*z.n)*z.n + z.q^u*z.n := by
          apply Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          rw [Nat.pow_succ]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt hz.2) _)
        _ ≤ _ := by
          rw [← Nat.mul_succ, Nat.pow_succ z.q, Nat.mul_right_comm (z.q^u) z.n]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hz.2)
  exact Nat.le_trans (Nat.le_add_right _ _) (bound p)

theorem coefficient_discount (hz : z.Valid) (hb : 0 < b) :
    ∃ m > 0, ∀ c : Nat, 2^(c/m)*z.n^c*b^(c/m) ≤ z.q^c := by
  let m := 2*b*z.n
  have hp : 0 < m := Nat.mul_pos (Nat.mul_pos (by decide) hb) hz.1
  have block : (2*b)*z.n^m ≤ z.q^m := by
    apply Nat.le_of_mul_le_mul_right _ hz.1
    rw [Nat.mul_right_comm]
    exact inverse_power hz m
  refine ⟨m,hp,?_⟩
  intro c
  have lift := Nat.pow_le_pow_left block (c/m)
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at lift
  have pad := Nat.mul_le_mul lift (Nat.pow_le_pow_left (Nat.le_of_lt hz.2) (c%m))
  rw [Nat.mul_assoc _ (z.n^_), ← Nat.pow_add, ← Nat.pow_add, Nat.div_add_mod] at pad
  rw [Nat.mul_right_comm]
  exact pad

/-- After weighting by a positive coefficient c, the bound decays by
at least a factor two per group. The requested weight is independent
of the auxiliary weight used for the comparison estimate. -/
theorem discounted_growth (hb : 3 ≤ b) (hz : z.Valid) :
    ∃ m > 0, ∃ D : Nat, ∀ (c H n lo : Nat) (clock x : Nat → Nat),
      UnitClocks clock lo n → x 0 ≤ H →
      (∀ i, i < n → ComparisonStep b H c (clock i) (x i) (x (i+1))) →
      ∀ t, t ≤ n → 2^(c/m)*z.n^c*x t ≤ z.q^c*D*(H+n) := by
  obtain ⟨m,hm,dis⟩ := coefficient_discount hz (by omega : 0 < b)
  obtain ⟨D,grow⟩ := coefficient_growth hb hm
  refine ⟨m,hm,D,?_⟩
  intro c H n lo clock x clocks start steps t ht
  have raw := grow c H n lo clock x clocks start steps t ht
  rw [Int.toNat_ofNat] at raw
  calc
    _ ≤ 2^(c/m)*z.n^c*(D*b^(c/m)*(H+n)) := Nat.mul_le_mul_left _ raw
    _ = (2^(c/m)*z.n^c*b^(c/m))*D*(H+n) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (dis c))

end Classification.General.Mass
