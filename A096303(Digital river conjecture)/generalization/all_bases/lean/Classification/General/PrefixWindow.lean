import Classification.General.LeftBlock

/-!
Discrete prefix selection for FastPlacement §3. The open interval for the
inner exponent n is specified by l*t < q*n < r*t. All cutoffs and estimates
use integers, including those for a signed local coefficient A.
-/

namespace Classification.General

variable {b l r q t h S j k Λ E : Nat}

/-- Bracket a number between two successive scaled powers, retaining a
prescribed lower bound on the exponent. -/
theorem scaled_power_window (hb : 2 ≤ b) {c s : Nat} (hc : 0 < c) (ht : c * b ^ s ≤ t) :
    ∃ k : Nat, s ≤ k ∧ c * b ^ k ≤ t ∧ t < c * b ^ (k+1) := by
  have hp : 0 < b := by omega
  suffices ∀ n : Nat, t < c * b ^ n →
      ∃ k : Nat, s ≤ k ∧ c * b ^ k ≤ t ∧ t < c * b ^ (k+1) from
    this t (Nat.lt_of_lt_of_le (pow_grows hb t) (Nat.le_mul_of_pos_left _ hc))
  intro n
  induction n with
  | zero =>
    intro h
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_right hp (Nat.zero_le s))
    omega
  | succ n ih =>
    intro h
    by_cases h' : t < c * b ^ n
    · exact ih h'
    refine ⟨n, ?_, by omega, h⟩
    by_cases he : n < s
    · have hle := Nat.mul_le_mul_left c (Nat.pow_le_pow_right hp he)
      exact False.elim (Nat.not_le_of_gt h (Nat.le_trans hle ht))
    omega

/- A fixed string of ones supplies the missing digit sum without changing
the leading digits or introducing a zero units digit. -/
private theorem fill_prefix (hb : 2 ≤ b) (hj : digits b j < S) :
    ∃ u : Nat, 0 < u ∧ ¬ b ∣ u ∧ u < b ^ (S - digits b j) ∧
      digits b j + digits b u = S ∧
      ∀ p : Nat, S - digits b j ≤ p →
        ¬ b ∣ j * b ^ p + u ∧ digits b (j * b ^ p + u) = S := by
  obtain ⟨u, hp, hn, hd, hu⟩ :=
    choose_block_prefix_small hb (e := 0) (d0 := S - digits b j) (by omega)
  refine ⟨u, hp, hn, hu, by omega, ?_⟩
  intro p h
  have hlow := Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega : 0 < b) h)
  have hdiv : b ∣ j * b ^ p :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_of_pow_dvd (by omega : 1 ≤ p) (Nat.dvd_refl _)) _
  rw [← Nat.dvd_add_iff_right hdiv, digits_prefix hb j p u hlow]
  exact ⟨hn, by omega⟩

/-- A fixed low field works for every sufficiently large gap after the
leading digits j. Its length is at most the missing digit sum. -/
theorem leading_prefix (hb : 2 ≤ b) (hj : digits b j < S) :
    ∃ low : Nat, 0 < low ∧ ¬ b ∣ low ∧ low < b ^ (S - digits b j) ∧
      digits b j + digits b low = S ∧
      ∀ h a θ n : Nat, a + (θ+n+n) + (S - digits b j) ≤ h →
        ∃ V : Nat, 0 < V ∧ ¬ b ∣ V ∧ digits b V = S ∧
          V * b ^ (θ+n+n) = j * b ^ (h-a) + low * b ^ (θ+n+n) ∧
          low * b ^ (θ+n+n) < b ^ (h-a) := by
  obtain ⟨low, hp, hn, hsmall, hd, fill⟩ := fill_prefix hb hj
  refine ⟨low, hp, hn, hsmall, hd, ?_⟩
  intro h a θ n hfit
  let p := h - a - (θ+n+n)
  have hgap : S - digits b j ≤ p := by unfold p; omega
  have heq : p + (θ+n+n) = h - a := by unfold p; omega
  obtain ⟨hunit, hsum⟩ := fill p hgap
  refine ⟨j * b ^ p + low, by omega, hunit, hsum, ?_, ?_⟩
  · rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, heq]
  · have hlt := Nat.lt_of_lt_of_le hsmall (Nat.pow_le_pow_right (by omega : 0 < b) hgap)
    rw [← heq, Nat.pow_add b p (θ+n+n)]
    exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega))

/- Use the first multiple of Q strictly above A. Any tail below Q
keeps the resulting value in the open interval (A,A+2Q). -/
private theorem rounded_prefix {A Q u : Nat} (hQ : 0 < Q) (hu : u < Q) :
    A < (A / Q + 1) * Q + u ∧ (A / Q + 1) * Q + u < A + 2 * Q := by
  have hlo := (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self (A / Q))
  have hhi := Nat.div_mul_le_self A Q
  rw [Nat.succ_mul] at hlo ⊢
  omega

/- Choose a prefix at scale b^k. The leading factor is bounded uniformly
in t, the shift Λ and the fixed translation E. -/
private theorem scaled_prefix (hb : 3 ≤ b) (hq : 0 < q) {a : Nat}
    (ha : ((b-1)*l + q) * (2*b) < b ^ a) (hs : (b-1)*a < S)
    (hE : E ≤ t) (ht : 2*q*b^(Λ+S) ≤ t) :
    ∃ U : Nat, digits b U = S ∧ ¬ b ∣ U ∧
      (b-1)*l*t + q*E < q*(U*b^Λ) ∧ q*(U*b^Λ) < (b-1)*l*t + q*E + t := by
  have hb2 : 2 ≤ b := by omega
  have hp : 0 < b := by omega
  obtain ⟨k, hks, hkt, htk⟩ := scaled_power_window hb2 (by omega : 0 < 2*q) ht
  let Q := q * b ^ k
  let A := (b-1)*l*t + q*E
  let m := A / Q + 1
  have hQ : 0 < Q := Nat.mul_pos hq (Nat.pow_pos hp)
  have hlead : m ≤ ((b-1)*l + q) * (2*b) := by
    have hle : A ≤ ((b-1)*l + q) * t := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left q hE) _
    have hmul := Nat.mul_lt_mul_of_pos_left htk (by omega : 0 < (b-1)*l + q)
    have heq : ((b-1)*l + q) * (2*q*b^(k+1)) = ((b-1)*l + q) * (2*b) * Q := by
      unfold Q
      rw [Nat.pow_succ]
      ac_rfl
    rw [heq] at hmul
    exact (Nat.div_lt_iff_lt_mul hQ).mpr (Nat.lt_of_le_of_lt hle hmul)
  have hd := digits_power_bound hb2 (Nat.lt_of_le_of_lt hlead ha)
  obtain ⟨u, _, _, hu, _, fill⟩ := fill_prefix hb2 (by omega : digits b m < S)
  let p := k - Λ
  have hgap : S - digits b m ≤ p := by unfold p; omega
  have heq : p + Λ = k := by unfold p; omega
  obtain ⟨hunit, hsum⟩ := fill p hgap
  have hlu : u * b ^ Λ < b ^ k := by
    have hlt := Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right hp hgap)
    rw [← heq, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos hp)
  have htail : q * (u * b ^ Λ) < Q := Nat.mul_lt_mul_of_pos_left hlu hq
  have hround := rounded_prefix (A := A) hQ htail
  have hwidth : 2 * Q ≤ t := by unfold Q; rw [← Nat.mul_assoc]; exact hkt
  refine ⟨m * b ^ p + u, hsum, hunit, ?_⟩
  rw [Nat.add_mul, Nat.mul_assoc m, ← Nat.pow_add, heq, Nat.mul_add,
      Nat.mul_left_comm q m]
  exact ⟨hround.1, Nat.lt_of_lt_of_le hround.2 (Nat.add_le_add_left hwidth A)⟩

/- Pass from the cleared interval for U to that for n. The digit congruence
is exactly the divisibility needed for n to be an integer. -/
private theorem prefix_exponent (hb : 3 ≤ b) (hlr : l < r) {U : Nat}
    (he : E % (b-1) = S % (b-1)) (hs : digits b U = S)
    (hlo : (b-1)*l*t + q*E < q*(U*b^Λ))
    (hhi : q*(U*b^Λ) < (b-1)*l*t + q*E + t) :
    ∃ n : Nat, (b-1)*n + E = U*b^Λ ∧ l*t < q*n ∧ q*n < r*t := by
  have hb2 : 2 ≤ b := by omega
  have hlt : E < U*b^Λ := Nat.lt_of_mul_lt_mul_left (a := q) (by omega)
  have hmod := digits_mod hb2 (U*b^Λ)
  rw [digits_shift hb2, hs, ← he] at hmod
  have hdiv : b-1 ∣ U*b^Λ - E := by
    have hx := Nat.mod_add_div (U*b^Λ) (b-1)
    have hy := Nat.mod_add_div E (b-1)
    rw [show U*b^Λ - E = (b-1)*(U*b^Λ/(b-1)) - (b-1)*(E/(b-1)) by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  obtain ⟨n, hn⟩ := hdiv
  have heq := Nat.eq_add_of_sub_eq (Nat.le_of_lt hlt) hn
  refine ⟨n, heq.symm, ?_, ?_⟩
  · rw [heq, Nat.mul_add, Nat.mul_left_comm q (b-1), Nat.mul_assoc (b-1) l] at hlo
    exact Nat.lt_of_mul_lt_mul_left (a := b-1) (by omega)
  · have hgap := Nat.mul_le_mul_right t
      (show (b-1)*l+1 ≤ (b-1)*r from Nat.mul_lt_mul_of_pos_left hlr (by omega))
    rw [Nat.succ_mul, Nat.mul_assoc (b-1) r] at hgap
    rw [heq, Nat.mul_add, Nat.mul_left_comm q (b-1)] at hhi
    exact Nat.lt_of_mul_lt_mul_left (a := b-1) (by omega)

/-- For every sufficiently large prescribed digit sum, one can choose an
inner exponent in the open rational window at every sufficiently large t.
The first cutoff does not depend on the shift, translation or lower bound N. -/
theorem prefix_window (hb : 3 ≤ b) (hl : 0 < l) (hlr : l < r) (hrq : r ≤ q) :
    ∃ S0 : Nat, ∀ S : Nat, S0 ≤ S → ∀ Λ E : Nat, E % (b-1) = S % (b-1) →
      ∀ N : Nat, ∃ t0 : Nat, ∀ t : Nat, t0 ≤ t → ∃ U n : Nat,
        digits b U = S ∧ ¬ b ∣ U ∧ (b-1)*n + E = U*b^Λ ∧
        N < n ∧ l*t < q*n ∧ q*n < r*t := by
  have hq : 0 < q := by omega
  have hcap : 1 * b ^ 0 ≤ ((b-1)*l + q) * (2*b) := by
    rw [Nat.pow_zero, Nat.one_mul]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨a, _, _, ha⟩ := scaled_power_window (by omega : 2 ≤ b) Nat.zero_lt_one hcap
  rw [Nat.one_mul] at ha
  refine ⟨(b-1)*(a+1)+1, ?_⟩
  intro S hs Λ E he N
  refine ⟨E + q*N + 2*q*b^(Λ+S), ?_⟩
  intro t ht
  obtain ⟨U, hsum, hunit, hlo, hhi⟩ := scaled_prefix (Λ := Λ) hb hq ha hs
    (by omega : E ≤ t) (by omega)
  obtain ⟨n, hn, hlow, hhigh⟩ := prefix_exponent hb hlr he hsum hlo hhi
  have hle := Nat.le_mul_of_pos_left t hl
  exact ⟨U, n, hsum, hunit, hn, Nat.lt_of_mul_lt_mul_left (a := q) (by omega), hlow, hhigh⟩

/-- The upper edge of the interval makes n strictly smaller than t. Thus
the leading prefix has arbitrarily much space even when r = q. -/
theorem prefix_margin (hb : 3 ≤ b) {n θ a N d0 : Nat} {A : Int}
    (hrq : r ≤ q) (hn : q*n < r*t) (hh : b ^ t ≤ h)
    (ht : 2 * (a + N + A.natAbs + 1) ≤ t)
    (balance : (d0 : Int) + ↑((b-1)*θ) + ↑((b-1)*n) + A = ↑(b ^ n : Nat) + 1) :
    a + (θ+n+n) + N ≤ h := by
  have hnt : n < t := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_le hn (Nat.mul_le_mul_right t hrq))
  have hscale : b ^ n * 2 ≤ h := by
    have hle := Nat.mul_le_mul_left (b ^ n) (by omega : 2 ≤ b)
    rw [← Nat.pow_succ] at hle
    exact Nat.le_trans hle (Nat.le_trans (Nat.pow_le_pow_right (by omega) hnt) hh)
  have ht' := pow_grows (by omega : 2 ≤ b) t
  have hθ := Nat.le_mul_of_pos_left θ (by omega : 0 < b-1)
  have h2 := Nat.mul_le_mul_right n (by omega : 2 ≤ b-1)
  have hA : -A ≤ (A.natAbs : Int) := by simpa using (Int.le_natAbs (a := -A))
  omega

/-- Select both prefixes at every sufficiently large outer height h.
The low field is fixed before the cutoffs N and L. The final inequality
makes its contribution smaller than one part in b^L of a leading unit. -/
theorem paired_prefix_window (hb : 3 ≤ b) (hl : 0 < l) (hlr : l < r) (hrq : r ≤ q) :
    ∃ S0 : Nat, ∀ S : Nat, S0 ≤ S → ∀ Λ E : Nat, E % (b-1) = S % (b-1) →
      ∀ (d0 j a T : Nat) (A : Int), digits b j < T →
        ((d0 : Int) + A) % ↑(b-1 : Nat) = 2 % ↑(b-1 : Nat) →
      ∃ low : Nat, 0 < low ∧ low < b ^ (T - digits b j) ∧
        ∀ N L : Nat, ∃ H0 : Nat, ∀ h : Nat, H0 ≤ h →
          ∃ t n U V θ : Nat, b ^ t ≤ h ∧ h < b ^ (t+1) ∧
            N < n ∧ l*t < q*n ∧ q*n < r*t ∧
            (b-1)*n + E = U*b^Λ ∧ ¬ b ∣ U ∧ digits b U = S ∧
            0 < V ∧ ¬ b ∣ V ∧ digits b V = T ∧ 0 < θ ∧
            (d0 : Int) + ↑((b-1)*θ) + ↑((b-1)*n) + A = ↑(b ^ n : Nat) + 1 ∧
            a + (θ+n+n) + L ≤ h ∧
            V * b ^ θ * b ^ (n+n) = j * b ^ (h-a) + low * b ^ (θ+n+n) ∧
            low * b ^ (θ+n+n) * b ^ L < b ^ (h-a) := by
  have hb2 : 2 ≤ b := by omega
  obtain ⟨S0, window⟩ := prefix_window hb hl hlr hrq
  refine ⟨S0, ?_⟩
  intro S hs Λ E he d0 j a T A hj hA
  obtain ⟨low, hp, _, hsmall, _, fill⟩ := leading_prefix hb2 hj
  refine ⟨low, hp, hsmall, ?_⟩
  intro N L
  obtain ⟨t0, choose⟩ := window S hs Λ E he (N + d0 + A.toNat)
  let s := t0 + 2 * (a + (T - digits b j + L) + A.natAbs + 1)
  refine ⟨b ^ s, ?_⟩
  intro h hh
  obtain ⟨t, hst, ht, ht'⟩ := scaled_power_window hb2 Nat.zero_lt_one
    (by rw [Nat.one_mul]; exact hh : 1 * b ^ s ≤ h)
  rw [Nat.one_mul] at ht ht'
  unfold s at hst
  obtain ⟨U, n, hu, hunit, hshift, hn, hlo, hhi⟩ := choose t (by omega)
  obtain ⟨θ, hθ, balance⟩ := choose_block_padding hb2 hA n (by omega)
  have hfit := prefix_margin (a := a) (N := T - digits b j + L) hb hrq hhi ht
    (by omega) balance
  obtain ⟨V, hv, hvunit, hsum, hform, _⟩ := fill h a θ n (by omega)
  refine ⟨t, n, U, V, θ, ht, ht', by omega, hlo, hhi, hshift, hunit, hu, hv, hvunit,
    hsum, hθ, balance, by omega, ?_, ?_⟩
  · rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.add_assoc θ]
    exact hform
  · have hmul := Nat.mul_lt_mul_of_pos_right hsmall
      (Nat.pow_pos (by omega) : 0 < b ^ (θ+n+n+L))
    rw [← Nat.pow_add] at hmul
    rw [Nat.mul_assoc, ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) (by omega))

end Classification.General
