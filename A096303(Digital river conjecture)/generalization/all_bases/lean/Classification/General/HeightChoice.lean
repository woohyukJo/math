import Classification.General.Digits

/-!
Height and prefix choices in FiniteBridge §5. Place isolated ones in the
base-b expansion, using two possible residue classes for each new digit.
-/

namespace Classification.General

/- In a bounded sequence, either the top value repeats or a tail avoids it. -/
private theorem bounded_repeat {M : Nat} (f : Nat → Nat) (hf : ∀ i, f i < M) :
    ∃ i j : Nat, i < j ∧ f i = f j := by
  induction M generalizing f with
  | zero => have := hf 0; omega
  | succ M ih =>
    by_cases h : ∃ i, f i = M
    · obtain ⟨i, hi⟩ := h
      by_cases h' : ∃ j, i < j ∧ f j = M
      · obtain ⟨j, hij, hj⟩ := h'
        exact ⟨i, j, hij, hi.trans hj.symm⟩
      have ht (j : Nat) : f (i + 1 + j) < M := by
        have := hf (i + 1 + j)
        have hne : f (i + 1 + j) ≠ M := fun heq => h' ⟨_, by omega, heq⟩
        omega
      obtain ⟨x, y, hxy, heq⟩ := ih (fun j => f (i + 1 + j)) ht
      exact ⟨i + 1 + x, i + 1 + y, by omega, heq⟩
    · apply ih f
      intro i
      have := hf i
      have hne : f i ≠ M := fun heq => h ⟨i, heq⟩
      omega

private theorem sub_dvd_of_mod_eq {x y M : Nat} (h : x % M = y % M) : M ∣ x - y := by
  have hx := Nat.mod_add_div x M
  have hy := Nat.mod_add_div y M
  rw [show x - y = M * (x / M) - M * (y / M) by omega]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

/- Sample powers at intervals N + 1. Cancelling the lower power in a
   repeated residue gives a return exponent already above N. -/
private theorem large_power_one {b M : Nat} (hb : 0 < b) (hM : 0 < M)
    (hg : Nat.gcd b M = 1) (N : Nat) : ∃ e : Nat, N < e ∧ b ^ e % M = 1 % M := by
  obtain ⟨i, j, hij, heq⟩ := bounded_repeat (M := M) (fun i => b ^ ((N + 1) * i) % M)
    (fun _ => Nat.mod_lt _ hM)
  let x := b ^ ((N + 1) * i)
  let y := b ^ ((N + 1) * j)
  let e := (N + 1) * (j - i)
  refine ⟨e, Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hij), ?_⟩
  have hdiv : M ∣ y - x := sub_dvd_of_mod_eq heq.symm
  have hmul : x * b ^ e = y := by
    unfold x y e
    rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hij)]
  have hpow : M ∣ x * (b ^ e - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, hmul]
    exact hdiv
  have hcop : Nat.gcd M x = 1 := (Nat.gcd_comm _ _).trans
    (Nat.gcd_pow_left_of_gcd_eq_one hg)
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul, hcop, Nat.one_mul] at hpow
  obtain ⟨q, hq⟩ := hpow
  rw [Nat.eq_add_of_sub_eq (Nat.pow_pos hb) hq, Nat.mul_add_mod]

/- A one at e contributes 1. Moving it to e + 1 contributes b instead. -/
private theorem sparse_steps {b M : Nat} (hb : 2 ≤ b) (hM : 0 < M)
    (hg : Nat.gcd b M = 1) (t k N : Nat) (hk : k ≤ t) :
    ∃ U : Nat, (0 < t → N < U) ∧ U % b = 1 ∧ digits b U = t + 1 ∧
      U % M = (t + 1 + (b - 1) * k) % M := by
  induction t generalizing k with
  | zero =>
    refine ⟨1, by omega, Nat.mod_eq_of_lt hb, digits_small hb 1 hb, ?_⟩
    simp [show k = 0 by omega]
  | succ t ih =>
    obtain ⟨x, _, hx, hs, hr⟩ := ih (k - 1) (by omega)
    obtain ⟨e, he, hpow⟩ := large_power_one (b := b) (by omega) hM hg (x + N)
    obtain ⟨q, hq, hw⟩ : ∃ q : Nat, x + N < q ∧
        (b ^ q + (b - 1) * (k - 1)) % M = (1 + (b - 1) * k) % M := by
      cases k with
      | zero => exact ⟨e, he, by simpa using hpow⟩
      | succ k =>
        refine ⟨e + 1, by omega, ?_⟩
        have hnext : b ^ (e + 1) % M = b % M := by
          rw [Nat.pow_succ, ← Nat.mod_mul_mod, hpow, Nat.mod_mul_mod, Nat.one_mul]
        rw [Nat.succ_sub_one, ← Nat.mod_add_mod, hnext, Nat.mod_add_mod,
            Nat.mul_succ, show 1 + ((b - 1) * k + (b - 1)) = b + (b - 1) * k by omega]
    have hbig := pow_grows hb q
    refine ⟨b ^ q + x, by omega, ?_, ?_, ?_⟩
    · have hd : b ∣ b ^ q := Nat.dvd_of_pow_dvd (by omega : 1 ≤ q) (Nat.dvd_refl _)
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod, hx]
    · have hp := digits_prefix hb 1 q x (by omega)
      rw [Nat.one_mul, digits_small hb 1 hb, hs] at hp
      omega
    · rw [← Nat.add_mod_mod, hr, Nat.add_mod_mod, Nat.add_left_comm,
          ← Nat.add_mod_mod, hw, Nat.add_mod_mod, ← Nat.add_assoc]

/- The compatible residues are obtained by adding k multiples of D, with
   k reduced modulo m. Use an extra multiple of m to avoid subtraction below zero. -/
private theorem residue_offset {D m n r : Nat} (hm : 0 < m) (ok : n % D = r % D) :
    ∃ k : Nat, k < m ∧ (n + D * k) % (D * m) = r % (D * m) := by
  let s := r / D + m * (n / D) - n / D
  have hshift : n + D * s = r + D * m * (n / D) := by
    have hle := Nat.le_mul_of_pos_left (n / D) hm
    have heq : n / D + s = r / D + m * (n / D) :=
      Nat.add_sub_of_le (Nat.le_trans hle (Nat.le_add_left _ _))
    have h := congrArg (D * ·) heq
    dsimp only at h
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at h
    have hn := Nat.mod_add_div n D
    have hr := Nat.mod_add_div r D
    omega
  have hred : n + D * s = n + D * (s % m) + D * m * (s / m) := by
    have h := congrArg (D * ·) (Nat.mod_add_div s m)
    dsimp only at h
    rw [Nat.mul_add, ← Nat.mul_assoc] at h
    omega
  refine ⟨s % m, Nat.mod_lt _ hm, ?_⟩
  calc
    _ = (n + D * s) % (D * m) := by rw [hred, Nat.add_mul_mod_self_left]
    _ = r % (D * m) := by rw [hshift, Nat.add_mul_mod_self_left]

private theorem coprime_height_modulus {b m : Nat} (hb : 2 ≤ b) (cop : Nat.gcd b m = 1) :
    Nat.gcd b ((b - 1) * m) = 1 := by
  rw [Nat.gcd_mul_left_right_of_gcd_eq_one cop, Nat.gcd_self_sub_right (by omega),
      Nat.gcd_one_right]

/-- Choose an arbitrarily large prefix with last digit one, a prescribed digit
sum and a compatible residue modulo (b - 1) * m. -/
theorem choose_sparse_unit {b m : Nat} (hb : 2 ≤ b) (hm : 0 < m)
    (cop : Nat.gcd b m = 1) (n r N : Nat) (large : m + 1 ≤ n)
    (ok : n % (b-1) = r % (b-1)) :
    ∃ U : Nat, N < U ∧ U % b = 1 ∧ digits b U = n ∧ U % ((b-1)*m) = r % ((b-1)*m) := by
  have hM : 0 < (b - 1) * m := Nat.mul_pos (by omega) hm
  obtain ⟨k, hk, heq⟩ := residue_offset hm ok
  obtain ⟨U, hU, hu, hs, hr⟩ :=
    sparse_steps hb hM (coprime_height_modulus hb cop) (n - 1) k N (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), heq] at hr
  exact ⟨U, hU (by omega), hu, by omega, hr⟩

/-- Prescribe the residue of the shifted number directly. A return exponent
above L provides the inverse of the shift without changing the digit sum. -/
theorem choose_sparse_shifted {b m : Nat} (hb : 2 ≤ b) (hm : 0 < m)
    (cop : Nat.gcd b m = 1) (n r N L : Nat) (large : m + 1 ≤ n)
    (ok : n % (b-1) = r % (b-1)) :
    ∃ U : Nat, N < U ∧ U % b = 1 ∧ digits b U = n ∧
      (U * b^L) % ((b-1)*m) = r % ((b-1)*m) := by
  have hM : 0 < (b - 1) * m := Nat.mul_pos (by omega) hm
  obtain ⟨e, he, hpow⟩ := large_power_one (by omega) hM (coprime_height_modulus hb cop) L
  have hc : n % (b - 1) = (r * b ^ (e - L)) % (b - 1) := by
    rw [← digits_mod hb (r * _), digits_shift hb, digits_mod hb, ok]
  obtain ⟨U, hU, hu, hs, hr⟩ := choose_sparse_unit hb hm cop n _ N large hc
  refine ⟨U, hU, hu, hs, ?_⟩
  rw [← Nat.mod_mul_mod, hr, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt he), ← Nat.mul_mod_mod, hpow, Nat.mul_mod_mod,
      Nat.mul_one]

/-- Factor m into a divisor of a power of b and a factor coprime to b.
A repeated gcd shows that the first factor has absorbed all possible
common factors. -/
theorem split_height_modulus {b m : Nat} (hm : 0 < m) :
    ∃ L u E0 : Nat, 0 < L ∧ 0 < u ∧ m = L * u ∧ L ∣ b ^ E0 ∧ Nat.gcd b u = 1 := by
  obtain ⟨i, j, hij, heq⟩ := bounded_repeat (M := m + 1) (fun i => Nat.gcd m (b ^ i))
    (fun _ => Nat.lt_succ_of_le (Nat.gcd_le_left _ hm))
  let L := Nat.gcd m (b ^ i)
  have hp : 0 < L := Nat.gcd_pos_of_pos_left _ hm
  have hL : L ∣ b ^ i := Nat.gcd_dvd_right _ _
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left m (b ^ i)
  have hup : 0 < u := Nat.pos_of_mul_pos_left (a := L) (by rw [← hu]; exact hm)
  refine ⟨L, u, i, hp, hup, hu, hL, ?_⟩
  have hd : L * Nat.gcd b u ∣ Nat.gcd m (b ^ j) := by
    apply Nat.dvd_gcd
    · rw [hu]
      exact Nat.mul_dvd_mul_left L (Nat.gcd_dvd_right b u)
    · apply Nat.dvd_trans _ (Nat.pow_dvd_pow b (show i + 1 ≤ j from hij))
      rw [Nat.pow_succ]
      exact Nat.mul_dvd_mul hL (Nat.gcd_dvd_left b u)
  rw [← heq] at hd
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_left hp (by rw [Nat.mul_one]; exact hd))

/-- Choose the initial offset R as large as needed. It satisfies the
constraint from L and any requested residue modulo b - 1 simultaneously. -/
theorem choose_height_offset {b L E0 : Nat} (hb : 2 ≤ b) (hL : L ∣ b ^ E0)
    (h0 R0 N : Nat) :
    ∃ R : Nat, N < R ∧ L ∣ (b - 1) * h0 + R ∧ R % (b - 1) = R0 % (b - 1) := by
  let s := (h0 + N + 1) * b ^ E0 - h0
  have hp : 0 < b ^ E0 := Nat.pow_pos (by omega)
  have hle := Nat.le_mul_of_pos_right (h0 + N + 1) hp
  have heq : h0 + s = (h0 + N + 1) * b ^ E0 := Nat.add_sub_of_le (by omega)
  refine ⟨R0 * b ^ E0 + (b - 1) * s, ?_, ?_, ?_⟩
  · have := Nat.le_mul_of_pos_left s (by omega : 0 < b - 1)
    omega
  · rw [Nat.add_left_comm, ← Nat.mul_add, heq, ← Nat.mul_assoc, ← Nat.add_mul]
    exact Nat.dvd_mul_left_of_dvd hL _
  · rw [Nat.add_mul_mod_self_left, ← digits_mod hb (R0 * _), digits_shift hb, digits_mod hb]

/-- Height choice for an arbitrary arithmetic progression. The modulus is
split before fixing the shift Λ, the translation E or the digit sum r. -/
theorem choose_height {b m : Nat} (hb : 2 ≤ b) (hm : 0 < m) (h0 : Nat) :
    ∃ L E0 : Nat, 0 < L ∧ L ∣ b^E0 ∧
      (∀ Λ E r : Nat, E0 ≤ Λ → m+1 ≤ r → L ∣ (b-1)*h0+E → E % (b-1) = r % (b-1) →
        ∀ N, ∃ h U : Nat, N < h ∧ h%m = h0%m ∧ U%b = 1 ∧ digits b U = r ∧
          (b-1)*h+E = U*b^Λ) := by
  obtain ⟨L, u, E0, hp, hup, hmu, hL, hg⟩ := split_height_modulus (b := b) hm
  refine ⟨L, E0, hp, hL, ?_⟩
  intro Λ E r hΛ hr hE hmod N
  let D := b - 1
  let A := D * h0 + E
  have hu : u ≤ m := hmu.symm ▸ Nat.le_mul_of_pos_left u hp
  have hc : r % D = A % D := by unfold A; rw [Nat.mul_add_mod]; exact hmod.symm
  obtain ⟨U, hbig, hu1, hs, hres⟩ := choose_sparse_shifted hb hup hg r A
    (A + D * N) Λ (by omega) hc
  let X := U * b ^ Λ
  have hX : A + D * N < X :=
    Nat.lt_of_lt_of_le hbig (Nat.le_mul_of_pos_right U (Nat.pow_pos (by omega)))
  -- The required difference is divisible by both D*u and L.
  have hd : D * u ∣ X - A := sub_dvd_of_mod_eq hres
  have hXL : L ∣ X := Nat.dvd_mul_left_of_dvd (Nat.dvd_trans hL (Nat.pow_dvd_pow b hΛ)) U
  have hdiff : L ∣ X - A := Nat.dvd_sub hXL hE
  have hcop : Nat.gcd L (D * u) = 1 := by
    have h := Nat.gcd_dvd_gcd_of_dvd_left (D * u) hL
    have hgu : Nat.gcd (b ^ E0) (D * u) = 1 :=
      Nat.gcd_pow_left_of_gcd_eq_one (coprime_height_modulus hb hg)
    rw [hgu] at h
    exact Nat.eq_one_of_dvd_one h
  obtain ⟨q, hq⟩ := hd
  rw [hq, ← Nat.dvd_gcd_mul_iff_dvd_mul, hcop, Nat.one_mul] at hdiff
  obtain ⟨z, hz⟩ := hdiff
  have heq : X = D * (m * z) + A := by
    rw [Nat.eq_add_of_sub_eq (by omega : A ≤ X) hq, hz, hmu]
    ac_rfl
  have hN : N < m * z := Nat.lt_of_mul_lt_mul_left (a := D) (by omega)
  refine ⟨h0 + m * z, U, by omega, Nat.add_mul_mod_self_left _ _ _, hu1, hs, ?_⟩
  change D * (h0 + m * z) + E = X
  rw [heq, Nat.mul_add, Nat.add_comm (D * h0), Nat.add_assoc]

end Classification.General
