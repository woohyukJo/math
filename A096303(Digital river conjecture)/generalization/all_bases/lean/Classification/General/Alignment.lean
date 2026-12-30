import Classification.Cycles
import Classification.General.Prelude

/-! Bounded phase alignment for the odd part of the digit modulus.
The arguments include zero residues, composite moduli, and `m = 1`. -/
namespace Classification

variable {b m e x y z : Nat}

private theorem pow_congr {u v : Nat} (h : u % m = v % m) (n : Nat) :
    2^n*u % m = 2^n*v % m := by
  rw [← Nat.mul_mod_mod, h, Nat.mul_mod_mod]

theorem SameCycle.refl (m x : Nat) : SameCycle m x x := ⟨0, 0, rfl⟩

theorem SameCycle.symm (h : SameCycle m x y) : SameCycle m y x := by
  obtain ⟨i, j, he⟩ := h
  exact ⟨j, i, he.symm⟩

theorem SameCycle.trans (h : SameCycle m x y) (g : SameCycle m y z) : SameCycle m x z := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨k, l, g⟩ := g
  refine ⟨k+i, j+l, ?_⟩
  have left := pow_congr h k
  have right := pow_congr g j
  rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm k j] at left
  rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_assoc, ← Nat.pow_add] at right
  exact left.trans right

theorem SameCycle.of_power {k : Nat} (h : 2^k*x % m = y % m) : SameCycle m x y :=
  ⟨k, 0, by simpa using h⟩

theorem SameCycle.of_mod (h : x % m = y % m) : SameCycle m x y :=
  SameCycle.of_power (k := 0) (by simpa using h)

/-- A shifted position stays on its original doubling orbit. -/
theorem SameCycle.of_term (hb : 2 ≤ b) (hD : m ∣ b-1) (e x t : Nat) :
    SameCycle m (x+e) (term b e x t+e) := by
  apply SameCycle.of_power (k := t)
  rw [← Nat.mod_mod_of_dvd _ hD, ← shifted hb, Nat.mod_mod_of_dvd _ hD]

theorem SameCycle.shift_terms (h : SameCycle m (x+e) (y+e)) (hb : 2 ≤ b)
    (hD : m ∣ b-1) (i j : Nat) :
    SameCycle m (term b e x i+e) (term b e y j+e) :=
  ((SameCycle.of_term hb hD e x i).symm.trans h).trans (SameCycle.of_term hb hD e y j)

theorem SameCycle.shift_terms_iff (hb : 2 ≤ b) (hD : m ∣ b-1) (e x y i j : Nat) :
    SameCycle m (term b e x i+e) (term b e y j+e) ↔ SameCycle m (x+e) (y+e) :=
  ⟨fun h => ((SameCycle.of_term hb hD e x i).trans h).trans
    (SameCycle.of_term hb hD e y j).symm, fun h => h.shift_terms hb hD i j⟩

namespace General

/- Among m+1 values in [0,m), two agree. If the last value never
appears earlier, use its slot for the top value and reduce the bound. -/
private theorem bounded_collision (m : Nat) (f : Nat → Nat) (hf : ∀ i ≤ m, f i < m) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  induction m generalizing f with
  | zero => have := hf 0 (Nat.le_refl _); omega
  | succ m ih =>
    by_cases hit : ∃ i ≤ m, f i = f (m+1)
    · obtain ⟨i, hi, same⟩ := hit
      exact ⟨i, m+1, by omega, Nat.le_refl _, same⟩
    have miss (i : Nat) (hi : i ≤ m) : f i ≠ f (m+1) := fun he => hit ⟨i, hi, he⟩
    let g := fun i => if f i = m then f (m+1) else f i
    have bound (i : Nat) (hi : i ≤ m) : g i < m := by
      have := hf i (by omega)
      have := hf (m+1) (Nat.le_refl _)
      have := miss i hi
      unfold g
      split <;> omega
    obtain ⟨i, j, hij, hj, he⟩ := ih g bound
    have := miss i (by omega)
    have := miss j hj
    refine ⟨i, j, hij, by omega, ?_⟩
    unfold g at he
    split at he <;> split at he <;> omega

/-- A positive return time for a given starting residue, with an explicit
upper bound independent of its common divisors with `m`. -/
theorem bounded_return (hm : m % 2 = 1) (x : Nat) :
    ∃ p : Nat, 0 < p ∧ p ≤ m ∧ 2^p*x % m = x % m := by
  obtain ⟨i, j, hij, hj, he⟩ := bounded_collision m (fun n => 2^n*x % m)
    (fun _ _ => Nat.mod_lt _ (by omega))
  refine ⟨j-i, by omega, by omega, ?_⟩
  apply odd_pow_two_cancel (t := i) hm
  rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hij)]
  exact he.symm

theorem return_add {p : Nat} (h : 2^p*x % m = x % m) (n k : Nat) :
    2^(n+p*k)*x % m = 2^n*x % m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_add, Nat.mul_assoc, pow_congr h, ih]

theorem return_mod {p : Nat} (h : 2^p*x % m = x % m) (n : Nat) :
    2^(n%p)*x % m = 2^n*x % m := by
  have he := return_add h (n%p) (n/p)
  rw [Nat.mod_add_div] at he
  exact he.symm

end General

/-- Reduce a meeting with arbitrary exponents to a single positive
forward exponent, bounded by any positive return time of the source. -/
theorem SameCycle.power_of_return (h : SameCycle m x y) (hm : m % 2 = 1)
    {p : Nat} (hp : 0 < p) (ret : 2^p*x % m = x % m) :
    ∃ k : Nat, 0 < k ∧ k ≤ p ∧ 2^k*x % m = y % m := by
  obtain ⟨i, j, he⟩ := h
  let u := i + p*(j+1) - j
  have ge : j ≤ i + p*(j+1) := by
    have := Nat.le_mul_of_pos_left (j+1) hp
    omega
  have reach : 2^u*x % m = y % m := by
    apply General.odd_pow_two_cancel (t := j) hm
    rw [← Nat.mul_assoc, ← Nat.pow_add, show j+u = i+p*(j+1) from Nat.add_sub_of_le ge,
        General.return_add ret, he]
  have small := (General.return_mod ret u).trans reach
  by_cases hz : u % p = 0
  · rw [hz, Nat.pow_zero, Nat.one_mul] at small
    exact ⟨p, hp, Nat.le_refl _, ret.trans small⟩
  exact ⟨u%p, by omega, Nat.le_of_lt (Nat.mod_lt _ hp), small⟩

theorem SameCycle.power (h : SameCycle m x y) (hm : m % 2 = 1) :
    ∃ k : Nat, 0 < k ∧ k ≤ m ∧ 2^k*x % m = y % m := by
  obtain ⟨p, hp, hpm, ret⟩ := General.bounded_return hm x
  obtain ⟨k, hk, hkp, hit⟩ := h.power_of_return hm hp ret
  exact ⟨k, hk, Nat.le_trans hkp hpm, hit⟩

/-- An occurrence in every interval of `m` consecutive positive times. -/
theorem SameCycle.power_after (h : SameCycle m x y) (hm : m % 2 = 1) (N : Nat) :
    ∃ k : Nat, N < k ∧ k ≤ N+m ∧ 2^k*x % m = y % m := by
  have to : SameCycle m x (2^N*x) := SameCycle.of_power (k := N) rfl
  obtain ⟨k, hk, hkm, hit⟩ := (to.symm.trans h).power hm
  exact ⟨N+k, by omega, by omega, by rw [Nat.add_comm N k, Nat.pow_add, Nat.mul_assoc, hit]⟩

/-- A return of one residue is a return of every residue on its cycle. -/
theorem SameCycle.transfer_return (h : SameCycle m x y) (hm : m % 2 = 1)
    {p : Nat} (ret : 2^p*x % m = x % m) : 2^p*y % m = y % m := by
  obtain ⟨k, _, _, hk⟩ := h.power hm
  rw [← pow_congr hk p, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm p k, Nat.pow_add,
      Nat.mul_assoc, pow_congr ret, hk]

theorem SameCycle.transfer_period (h : SameCycle m x y) (hm : m % 2 = 1)
    {p : Nat} (hp : General.LeastKey m x x p) : General.LeastKey m y y p :=
  ⟨hp.pos, h.transfer_return hm hp.hit, fun u hu ret => hp.least u hu (h.symm.transfer_return hm ret)⟩

/-- A bounded version of `SameCycle.align` with the second time fixed. -/
theorem SameCycle.align_bounded (h : SameCycle m (x+e) (y+e)) (hb : 2 ≤ b)
    (hm : m % 2 = 1) {α : Nat} (hD : b-1 = 2^α*m) :
    ∃ k : Nat, 0 < k ∧ k ≤ m ∧
      (term b e x (α+k)+e) % (b-1) = (term b e y α+e) % (b-1) := by
  obtain ⟨k, hpos, hle, he⟩ := h.power hm
  refine ⟨k, hpos, hle, ?_⟩
  rw [shifted hb, shifted hb, hD, Nat.pow_add, Nat.mul_assoc, Nat.mul_mod_mul_left,
      Nat.mul_mod_mul_left, he]

namespace General

theorem sameCycle_iff_power (hm : m % 2 = 1) :
    SameCycle m x y ↔ ∃ k : Nat, 2^k*x % m = y % m := by
  constructor
  · intro h
    obtain ⟨k, _, _, he⟩ := h.power hm
    exact ⟨k, he⟩
  rintro ⟨k, hk⟩
  exact SameCycle.of_power hk

theorem sameCycle_iff_bounded_power (hm : m % 2 = 1) :
    SameCycle m x y ↔ ∃ k : Nat, 0 < k ∧ k ≤ m ∧ 2^k*x % m = y % m := by
  refine ⟨fun h => h.power hm, ?_⟩
  rintro ⟨k, _, _, hk⟩
  exact SameCycle.of_power hk

/-- The least positive return time divides every return time, including zero. -/
theorem LeastKey.return_iff {p : Nat} (hp : LeastKey m x x p) (n : Nat) :
    2^n*x % m = x % m ↔ p ∣ n := by
  have he := return_mod hp.hit n
  constructor
  · intro hn
    apply Nat.dvd_of_mod_eq_zero
    by_cases h : n % p = 0
    · exact h
    have := hp.least _ (by omega : 0 < n%p) (he.trans hn)
    have := Nat.mod_lt n hp.pos
    omega
  · intro hd
    rw [Nat.mod_eq_zero_of_dvd hd, Nat.pow_zero, Nat.one_mul] at he
    exact he.symm

/-- The cycle has a common least period, bounded by the whole modulus. -/
theorem cycle_period (hm : m % 2 = 1) (x : Nat) :
    ∃ p : Nat, LeastKey m x x p ∧ p ≤ m ∧ ∀ z, SameCycle m x z → LeastKey m z z p := by
  obtain ⟨hp, hpm⟩ := firstKey_spec (bounded_return hm x)
  exact ⟨_, hp, hpm, fun _ h => h.transfer_period hm hp⟩

/-- One exponent returns every residue, with a prescribed strict lower
bound and an explicit upper bound. -/
theorem uniform_period_after (hm : m % 2 = 1) (N : Nat) :
    ∃ p : Nat, N < p ∧ p ≤ N+m ∧ ∀ z : Nat, 2^p*z % m = z % m := by
  obtain ⟨p, hp, hpm, ret⟩ := (SameCycle.refl m 1).power_after hm N
  rw [Nat.mul_one] at ret
  refine ⟨p, hp, hpm, ?_⟩
  intro z
  rw [← Nat.mod_mul_mod, ret, Nat.mod_mul_mod, Nat.one_mul]

theorem uniform_period (hm : m % 2 = 1) :
    ∃ p : Nat, 0 < p ∧ p ≤ m ∧ ∀ z : Nat, 2^p*z % m = z % m := by
  simpa using uniform_period_after hm 0

variable {M η : Nat}

/-- Least positive exponents for the entire family, bounded by the
actual length of the common cycle. The family need not be nonempty. -/
theorem cycle_keys_period (hm : m % 2 = 1) (ζ : Fin M → Nat)
    (h : ∀ i, SameCycle m (ζ i) η) :
    ∃ ℓ : Nat, LeastKey m η η ℓ ∧ ℓ ≤ m ∧
      (∀ z, SameCycle m η z → LeastKey m z z ℓ) ∧
      ∃ k : Fin M → Nat, (∀ i, LeastKey m η (ζ i) (k i)) ∧ (∀ i, k i ≤ ℓ) := by
  obtain ⟨ℓ, hp, hpm, ret⟩ := cycle_period hm η
  refine ⟨ℓ, hp, hpm, ret, choose_keys ζ ?_⟩
  intro i
  exact (h i).power_of_return hm hp.pos (ret _ (h i).symm).hit

theorem cycle_keys (hm : m % 2 = 1) (ζ : Fin M → Nat)
    (h : ∀ i, SameCycle m (ζ i) η) :
    ∃ k : Fin M → Nat, (∀ i, LeastKey m η (ζ i) (k i)) ∧ (∀ i, k i ≤ m) :=
  choose_keys ζ (fun i => (h i).power hm)

/-- The two-exponent definition and the single-power criterion are
equivalent for every odd modulus. -/
theorem exactCycles_iff_power (hm : m % 2 = 1) :
    ExactCycles b m e ↔ ∀ x y, Permitted e x → Permitted e y →
      (Meet b e x y ↔ ∃ k : Nat, 2^k*(x+e) % m = (y+e) % m) := by
  simp only [ExactCycles, sameCycle_iff_power hm]

theorem exactCycles_iff_bounded_power (hm : m % 2 = 1) :
    ExactCycles b m e ↔ ∀ x y, Permitted e x → Permitted e y →
      (Meet b e x y ↔ ∃ k : Nat, 0 < k ∧ k ≤ m ∧ 2^k*(x+e) % m = (y+e) % m) := by
  simp only [ExactCycles, sameCycle_iff_bounded_power hm]

/-- If `m` divides the digit modulus, necessity is automatic. Only
meeting for each positive bounded exponent remains to be proved. -/
theorem exactCycles_iff_power_suffices (hb : 2 ≤ b) (hD : m ∣ b-1) (hm : m % 2 = 1) :
    ExactCycles b m e ↔ ∀ x y, Permitted e x → Permitted e y →
      ∀ k : Nat, 0 < k → k ≤ m → 2^k*(x+e) % m = (y+e) % m → Meet b e x y := by
  constructor
  · intro exactC x y hx hy _ _ _ he
    exact (exactC x y hx hy).mpr (SameCycle.of_power he)
  · intro meet x y hx hy
    refine ⟨fun h => h.cycle hb hD, ?_⟩
    intro h
    obtain ⟨k, hp, hle, hit⟩ := h.power hm
    exact meet x y hx hy k hp hle hit

end General

end Classification
