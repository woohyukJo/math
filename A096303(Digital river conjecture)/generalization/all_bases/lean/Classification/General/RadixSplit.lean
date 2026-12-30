import Init

/-!
The divisibility step in the triangular interpolation of FiniteBridge §2.
Only tests up to the current diagonal entry are needed. The base can be composite.
-/

namespace Classification.General

/- Split off factors of the base until the remaining factor is coprime to it. -/
private theorem split_factors {b j : Nat} (hj : 0 < j) :
    ∃ k t r : Nat, 0 < k ∧ 0 < t ∧ j = k * t ∧ Nat.gcd k b = 1 ∧ t ∣ b ^ (r + 1) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hg : Nat.gcd j b = 1
    · exact ⟨j, 1, 0, hj, Nat.zero_lt_one, (Nat.mul_one j).symm, hg, Nat.one_dvd _⟩
    have hp := Nat.gcd_pos_of_pos_left b hj
    obtain ⟨k, t, r, hk, ht, heq, hkb, htdiv⟩ :=
      ih (j / Nat.gcd j b) (Nat.div_lt_self hj (by omega)) (Nat.div_gcd_pos_of_pos_left b hj)
    refine ⟨k, t * Nat.gcd j b, r + 1, hk, Nat.mul_pos ht hp, ?_, hkb, ?_⟩
    · rw [← Nat.mul_assoc, ← heq, Nat.div_mul_cancel (Nat.gcd_dvd_left j b)]
    · rw [Nat.pow_succ b (r + 1)]
      exact Nat.mul_dvd_mul htdiv (Nat.gcd_dvd_right j b)

/- Euclid's algorithm with coefficients taken modulo m + 1. -/
private theorem gcd_combination (a b m : Nat) :
    ∃ x y q : Nat, a * x + b * y = Nat.gcd a b + (m + 1) * q := by
  induction a, b using Nat.gcd.induction with
  | H0 b => exact ⟨0, 1, 0, by simp⟩
  | H1 a b _ ih =>
    obtain ⟨x, y, q, heq⟩ := ih
    refine ⟨y + m * (b / a) * x, x, q + a * (b / a) * x, ?_⟩
    have hbx : b * x = b % a * x + a * (b / a) * x := by
      rw [← Nat.add_mul, Nat.mod_add_div]
    rw [Nat.gcd_rec a b, Nat.mul_add (m + 1), ← Nat.add_assoc, ← heq,
        Nat.succ_mul m, hbx, Nat.mul_add]
    ac_rfl

/- A coprime step k lets us realize all divisibility tests at divisors of M
   for a positive target A, including after multiplication by any w. -/
private theorem lift_tests {k M A : Nat} (hM : 0 < M) (hA : 0 < A) (hg : Nat.gcd k M = 1) :
    ∃ h : Nat, ∀ w d : Nat, d ∣ M → (d ∣ w * (1 + k * h) ↔ d ∣ w * A) := by
  cases M with
  | zero => omega
  | succ m =>
    obtain ⟨x, y, q, heq⟩ := gcd_combination k (m + 1) m
    rw [hg] at heq
    refine ⟨x * (A - 1), ?_⟩
    intro w d hd
    have hadd : 1 + k * (x * (A - 1)) + (m + 1) * (y * (A - 1)) =
        A + (m + 1) * (q * (A - 1)) := by
      rw [← Nat.mul_assoc k, ← Nat.mul_assoc (m + 1) y, Nat.add_assoc, ← Nat.add_mul,
          heq, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.add_sub_of_le hA,
          Nat.mul_assoc]
    rw [Nat.dvd_add_iff_left (Nat.dvd_mul_left_of_dvd
            (Nat.dvd_mul_right_of_dvd hd (y * (A - 1))) w),
        ← Nat.mul_add, hadd, Nat.mul_add,
        ← Nat.dvd_add_iff_left (Nat.dvd_mul_left_of_dvd
            (Nat.dvd_mul_right_of_dvd hd (q * (A - 1))) w)]

/- At a positive product below the modulus, tests at larger powers are
   automatically false on both sides. -/
private theorem lift_radix {b k A n : Nat} (hb : 0 < b) (hA : 0 < A) (hg : Nat.gcd k b = 1) :
    ∃ h : Nat, ∀ w : Nat, 0 < w → w * A < b ^ n → ∀ d : Nat,
      (b ^ d ∣ w * (1 + k * h) ↔ b ^ d ∣ w * A) := by
  obtain ⟨h, heq⟩ := lift_tests (M := b ^ n) (Nat.pow_pos hb) hA
    (Nat.gcd_pow_right_of_gcd_eq_one hg)
  refine ⟨h, ?_⟩
  intro w hw hlt d
  by_cases hd : d ≤ n
  · exact heq w _ (Nat.pow_dvd_pow b hd)
  have hnd : ¬ b ^ n ∣ w * A := fun hdiv =>
    Nat.not_le_of_gt hlt (Nat.le_of_dvd (Nat.mul_pos hw hA) hdiv)
  have hdvd := Nat.pow_dvd_pow b (Nat.le_of_not_ge hd)
  constructor
  · intro hdiv
    exact False.elim (hnd ((heq w _ (Nat.dvd_refl _)).mp (Nat.dvd_trans hdvd hdiv)))
  · intro hdiv
    exact False.elim (hnd (Nat.dvd_trans hdvd hdiv))

/-- The progressions give identical counts of trailing zeros before index t.
At t they give exactly r and r + 1 zeros, respectively. -/
theorem split_radix {b j : Nat} (hb : 2 ≤ b) (hj : 0 < j) (hn : ¬ b ∣ j) :
    ∃ k t r h0 h1 : Nat, 0 < k ∧ 0 < t ∧ j = k*t ∧
      (∀ w : Nat, 0 < w → w < t → ∀ d : Nat, (b^d ∣ w*(1+k*h0) ↔ b^d ∣ w*(1+k*h1))) ∧
      (b^r ∣ t*(1+k*h0)) ∧ ¬(b^(r+1) ∣ t*(1+k*h0)) ∧
      (b^(r+1) ∣ t*(1+k*h1)) ∧ ¬(b^(r+2) ∣ t*(1+k*h1)) := by
  obtain ⟨k, t, r, hk, ht, hjt, hg, a, ha⟩ := split_factors (b := b) hj
  have hp : 0 < b := by omega
  have hap : 0 < a := Nat.pos_of_mul_pos_left (a := t) (by rw [← ha]; exact Nat.pow_pos hp)
  let c := Nat.gcd a (b ^ r)
  have hcp : 0 < c := Nat.gcd_pos_of_pos_left _ hap
  have hca : c ∣ a := Nat.gcd_dvd_left _ _
  -- Truncating a to its gcd with b^r preserves every test through r.
  have hlow (w d : Nat) (hd : d ≤ r) : b ^ d ∣ w * c ↔ b ^ d ∣ w * a := by
    rw [show w * c = Nat.gcd (w * a) (w * b ^ r) from (Nat.gcd_mul_left _ _ _).symm,
        Nat.dvd_gcd_iff, and_iff_left (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow b hd) w)]
  have hta : t * a < b ^ (r + 2) := by
    rw [← ha]
    exact Nat.pow_lt_pow_succ hb
  have htc : t * c < b ^ (r + 2) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left t (Nat.le_of_dvd hap hca)) hta
  obtain ⟨h0, e0⟩ := lift_radix (n := r + 2) hp hcp hg
  obtain ⟨h1, e1⟩ := lift_radix (n := r + 2) hp hap hg
  refine ⟨k, t, r, h0, h1, hk, ht, hjt, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw hwt d
    have hwa := Nat.mul_lt_mul_of_pos_right hwt hap
    have hwc := Nat.mul_lt_mul_of_pos_right hwt hcp
    rw [e0 w hw (Nat.lt_trans hwc htc) d, e1 w hw (Nat.lt_trans hwa hta) d]
    by_cases hd : d ≤ r
    · exact hlow w d hd
    have hnd : ¬ b ^ d ∣ w * a := by
      intro hdiv
      have hlo := Nat.pow_dvd_of_le_of_pow_dvd (m := r + 1) (by omega) hdiv
      rw [ha] at hlo
      exact Nat.not_le_of_gt hwa (Nat.le_of_dvd (Nat.mul_pos hw hap) hlo)
    exact ⟨fun h => Nat.dvd_trans h (Nat.mul_dvd_mul_left w hca), fun h => False.elim (hnd h)⟩
  · rw [e0 t ht htc, hlow t r (Nat.le_refl _), ← ha]
    exact Nat.pow_dvd_pow b (Nat.le_succ _)
  · rw [e0 t ht htc]
    intro hdiv
    have htb := Nat.dvd_trans hdiv (Nat.mul_dvd_mul_left t (Nat.gcd_dvd_right a (b ^ r)))
    rw [Nat.pow_succ, Nat.mul_comm t] at htb
    apply hn
    rw [hjt]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp) htb) k
  · rw [e1 t ht hta, ← ha]
    exact Nat.dvd_refl _
  · rw [e1 t ht hta]
    exact fun h => Nat.not_le_of_gt hta (Nat.le_of_dvd (Nat.mul_pos ht hap) h)

end Classification.General
