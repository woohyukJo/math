import Classification.Core

/-! Initial decreasing rows in FiniteBridge §3. The counter `t` records
elapsed steps. The row dynamics are natural-valued even for signed `A`,
once `a0 = R+A` and `c = d0+A` have been made nonnegative. -/
namespace Classification.General

def leadCost (b c τ u : Nat) : Nat :=
  if u+2 ≤ τ then c + digits b (τ-2-u) else 0

def leadRun (b c τ x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => step b 0 (leadRun b c τ x t) + leadCost b c τ t

def leadStart (b a0 τ w : Nat) := a0 + step b 0 w + digits b τ

variable {b m c τ a0 w t ζ : Nat}

/-- After the last positive lead, the remaining zero translations are
ordinary iterations with no drift. -/
theorem leadRun_tail (ht : τ ≤ t+1) (b c x n : Nat) :
    leadRun b c τ x (t+n) = term b 0 (leadRun b c τ x t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, leadRun, ih, leadCost, if_neg (by omega), Nat.add_zero, term]

private theorem lead_digits (hb : 2 ≤ b) (hm : m ∣ b-1) (x : Nat) :
    digits b x % m = x % m := by
  rw [← Nat.mod_mod_of_dvd (digits b x) hm, digits_mod hb, Nat.mod_mod_of_dvd _ hm]

theorem lead_step_mod (hb : 2 ≤ b) (hm : m ∣ b-1) (x : Nat) :
    step b 0 x % m = 2*x % m := by
  rw [step, Nat.add_zero, ← Nat.add_mod_mod, lead_digits hb hm, Nat.add_mod_mod, Nat.two_mul]

private theorem lead_cost_correction (hb : 2 ≤ b) (hm : m ∣ b-1) (hc : c % m = 2 % m)
    (τ t : Nat) :
    (leadCost b c τ t + (τ-1-(t+1))) % m = 2*(τ-1-t) % m := by
  unfold leadCost
  split
  · rw [← Nat.mod_add_mod, Nat.add_mod c, hc, lead_digits hb hm, ← Nat.add_mod,
        Nat.mod_add_mod]
    congr 1
    omega
  · rw [show τ-1-(t+1) = 0 by omega, show τ-1-t = 0 by omega, Nat.mul_zero]

/-- During the first rows there is a residual term `τ-1-t`, truncated
at zero. Each cost converts the doubled previous term into the next one. -/
theorem lead_phase_with_cost (hb : 2 ≤ b) (hm : m ∣ b-1) (hc : c % m = 2 % m)
    {x : Nat} (h0 : (x + 2*ζ + (τ-1)) % m = 0) (t : Nat) :
    (leadRun b c τ x t + 2^(t+1)*ζ + (τ-1-t)) % m = 0 := by
  induction t with
  | zero => simpa [leadRun] using h0
  | succ t ih =>
    let y := leadRun b c τ x t
    let z := 2^(t+1)*ζ
    rw [leadRun, Nat.pow_succ 2 (t+1), Nat.mul_comm (2^(t+1)) 2, Nat.mul_assoc]
    have regroup : step b 0 y + leadCost b c τ t + 2*z + (τ-1-(t+1)) =
        step b 0 y + (2*z + (leadCost b c τ t + (τ-1-(t+1)))) := by omega
    rw [regroup, ← Nat.mod_add_mod, lead_step_mod hb hm, Nat.mod_add_mod,
        ← Nat.add_assoc, ← Nat.add_mod_mod, lead_cost_correction hb hm hc, Nat.add_mod_mod,
        ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_mod_mod, ih, Nat.mul_zero, Nat.zero_mod]

/-- The unassigned offsets satisfy the phase invariant after all leads
have been exhausted, as in (6) of FiniteBridge. -/
theorem lead_phase (hb : 2 ≤ b) (hm : m ∣ b-1) (hc : c % m = 2 % m) (hτ : 1 ≤ τ)
    (h0 : (leadStart b a0 τ w + 2*ζ + (τ-1)) % m = 0) (htime : τ ≤ t) :
    (leadRun b c τ (leadStart b a0 τ w) t + 2^(t+1)*ζ) % m = 0 := by
  have h := lead_phase_with_cost hb hm hc h0 t
  have ht := Nat.lt_of_lt_of_le (Nat.sub_lt hτ (by decide : 0 < 1)) htime
  rwa [Nat.sub_eq_zero_of_le (Nat.le_of_lt ht), Nat.add_zero] at h

variable {R d0 : Nat} {A : Int}

/-- Reduce the chosen integer congruence for `d0+A` to the modulus `m`. -/
theorem lead_hc (hm : m ∣ b-1) (hc : (c : Int) = d0+A)
    (hd : ((d0 : Int)+A) % ↑(b-1) = (2 : Int) % ↑(b-1)) :
    c % m = 2 % m := by
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_emod, Int.ofNat_emod, hc, Int.ofNat_two,
      ← Int.emod_emod_of_dvd ((d0 : Int)+A) (Int.ofNat_dvd.mpr hm), hd,
      Int.emod_emod_of_dvd _ (Int.ofNat_dvd.mpr hm)]

/-- The initial congruence of the natural-valued offset follows from
the signed definition of the phase and the two chosen residues. -/
theorem lead_h0 (hb : 2 ≤ b) (hm : m ∣ b-1) (hτ : 1 ≤ τ)
    (ha : (a0 : Int) = R+A)
    (hr : ((R : Int) % ↑(b-1) + (d0 : Int) % ↑(b-1)) % ↑(b-1) = (1 : Int) % ↑(b-1))
    (hd : ((d0 : Int)+A) % ↑(b-1) = (2 : Int) % ↑(b-1))
    (hζ : ((ζ : Int)+τ+w+A) % ↑m = (1 : Int) % ↑m) :
    (leadStart b a0 τ w + 2*ζ + (τ-1)) % m = 0 := by
  rw [← Int.add_emod] at hr
  have dr := Int.dvd_trans (Int.ofNat_dvd.mpr hm)
    (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hr))
  have dd := Int.dvd_trans (Int.ofNat_dvd.mpr hm)
    (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hd))
  have dz := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hζ)
  have ds (x : Nat) : (m : Int) ∣ (digits b x : Int) - x := by
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.ofNat_emod, ← Int.ofNat_emod,
        lead_digits hb hm]
  have heq : (↑(leadStart b a0 τ w + 2*ζ + (τ-1)) : Int) =
      (((R : Int)+d0-1) - ((d0 : Int)+A-2)) +
        (((ζ : Int)+τ+w+A-1) + ((ζ : Int)+τ+w+A-1)) +
        (((digits b w : Int)-w) + ((digits b τ : Int)-τ)) := by
    unfold leadStart step
    omega
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_emod, Int.ofNat_zero, heq]
  exact Int.emod_eq_zero_of_dvd
    (Int.dvd_add (Int.dvd_add (Int.dvd_sub dr dd) (Int.dvd_add dz dz)) (Int.dvd_add (ds w) (ds τ)))

/-- Apply the phase calculation directly to the integer choices in (5). -/
theorem lead_phase_int (hb : 2 ≤ b) (hm : m ∣ b-1) (hτ : 1 ≤ τ)
    (ha : (a0 : Int) = R+A) (hc : (c : Int) = d0+A)
    (hr : ((R : Int) % ↑(b-1) + (d0 : Int) % ↑(b-1)) % ↑(b-1) = (1 : Int) % ↑(b-1))
    (hd : ((d0 : Int)+A) % ↑(b-1) = (2 : Int) % ↑(b-1))
    (hζ : ((ζ : Int)+τ+w+A) % ↑m = (1 : Int) % ↑m) (htime : τ ≤ t) :
    (leadRun b c τ (leadStart b a0 τ w) t + 2^(t+1)*ζ) % m = 0 :=
  lead_phase hb hm (lead_hc hm hc hd) hτ (lead_h0 hb hm hτ ha hr hd hζ) htime

/-- The least positive doubling exponent to a prescribed phase. -/
structure LeastKey (m η ζ k : Nat) : Prop where
  pos : 0 < k
  hit : 2^k*ζ % m = η % m
  least : ∀ u, 0 < u → 2^u*ζ % m = η % m → k ≤ u

/-- Search through the first `N` positive exponents, returning zero if
none reaches the requested phase. -/
def firstKey (m η ζ : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := firstKey m η ζ n
    if k ≠ 0 then k else if 2^(n+1)*ζ % m = η % m then n+1 else 0

private theorem firstKey_cases (m η ζ N : Nat) :
    (firstKey m η ζ N = 0 ∧ ∀ k, 0 < k → k ≤ N → 2^k*ζ % m ≠ η % m) ∨
    (LeastKey m η ζ (firstKey m η ζ N) ∧ firstKey m η ζ N ≤ N) := by
  induction N with
  | zero => exact .inl ⟨rfl, by omega⟩
  | succ n ih =>
    rcases ih with ⟨he, hn⟩ | ⟨hkey, hle⟩
    · by_cases h : 2^(n+1)*ζ % m = η % m
      · have next : firstKey m η ζ (n+1) = n+1 := by simp [firstKey, he, h]
        rw [next]
        refine .inr ⟨⟨Nat.succ_pos _, h, ?_⟩, Nat.le_refl _⟩
        intro u hu hit
        by_cases le : u ≤ n
        · exact False.elim (hn u hu le hit)
        omega
      · have next : firstKey m η ζ (n+1) = 0 := by simp [firstKey, he, h]
        refine .inl ⟨next, ?_⟩
        intro u hu hle
        by_cases le : u ≤ n
        · exact hn u hu le
        rwa [show u = n+1 by omega]
    · have ne := Nat.ne_of_gt hkey.pos
      have next : firstKey m η ζ (n+1) = firstKey m η ζ n := by simp [firstKey, ne]
      rw [next]
      exact .inr ⟨hkey, Nat.le_succ_of_le hle⟩

theorem firstKey_spec {m η ζ N : Nat}
    (h : ∃ k, 0 < k ∧ k ≤ N ∧ 2^k*ζ % m = η % m) :
    LeastKey m η ζ (firstKey m η ζ N) ∧ firstKey m η ζ N ≤ N := by
  rcases firstKey_cases m η ζ N with ⟨_, hn⟩ | good
  · obtain ⟨k, hk, le, hit⟩ := h
    exact False.elim (hn k hk le hit)
  exact good

theorem choose_keys {M m η N : Nat} (ζ : Fin M → Nat)
    (h : ∀ i, ∃ u, 0 < u ∧ u ≤ N ∧ 2^u*ζ i % m = η % m) :
    ∃ k : Fin M → Nat, (∀ i, LeastKey m η (ζ i) (k i)) ∧ (∀ i, k i ≤ N) :=
  ⟨fun i => firstKey m η (ζ i) N, fun i => (firstKey_spec (h i)).1,
    fun i => (firstKey_spec (h i)).2⟩

/-- A power of two can be cancelled modulo an odd number. The inverse
of two is represented by `(m+1)/2`. -/
theorem odd_pow_two_cancel {m t x y : Nat} (hm : m % 2 = 1)
    (h : 2^t*x % m = 2^t*y % m) : x % m = y % m := by
  let u := (m+1)/2
  have inv (z : Nat) : u^t*(2^t*z % m) % m = z % m := by
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mul_pow, show u*2 = m+1 by unfold u; omega]
    clear h
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.pow_succ, Nat.mul_comm ((m+1)^t), Nat.mul_assoc, Nat.succ_mul, Nat.mul_add_mod, ih]
  rw [← inv x, h, inv]

theorem lead_residue_eq {m x y p q : Nat} (hm : 0 < m)
    (hx : (x+p) % m = 0) (hy : (y+q) % m = 0) (he : x % m = y % m) :
    p % m = q % m := by
  have h : (x+p) % m = (x+q) % m := by
    rw [hx, ← Nat.mod_add_mod, he, Nat.mod_add_mod, hy]
  let u := m-x%m
  have hu : (u+x) % m = 0 := by
    have := Nat.mod_lt x hm
    rw [← Nat.add_mod_mod, show u+x%m = m by unfold u; omega, Nat.mod_self]
  have inv (r : Nat) : (u+(x+r)%m) % m = r % m := by
    rw [Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod, hu, Nat.zero_add]
  rw [← inv p, h, inv]

/-- Equal source and destination residues give the same correction. -/
theorem LeastKey.eq_of_mod {m η θ ζ ξ k r : Nat}
    (hk : LeastKey m η ζ k) (hr : LeastKey m θ ξ r)
    (hζ : ζ % m = ξ % m) (hη : η % m = θ % m) : k = r := by
  have same (u : Nat) : 2^u*ζ % m = 2^u*ξ % m := by
    rw [← Nat.mul_mod_mod, hζ, Nat.mul_mod_mod]
  exact Nat.le_antisymm
    (hk.least _ hr.pos ((same _).trans (hr.hit.trans hη.symm)))
    (hr.least _ hk.pos ((same _).symm.trans (hk.hit.trans hη)))

/-- Compare just two unassigned members without any assumption on
members that have already been assigned a row. -/
theorem eq_key_pair {m t η x y ζ ξ k r : Nat} (hm : m % 2 = 1)
    (hk : LeastKey m η ζ k) (hr : LeastKey m η ξ r)
    (hx : (x + 2^t*ζ) % m = 0) (hy : (y + 2^t*ξ) % m = 0)
    (he : x % m = y % m) : k = r := by
  have hζ := odd_pow_two_cancel hm (lead_residue_eq (by omega) hx hy he)
  exact hk.eq_of_mod hr hζ rfl

/-- The phase invariant recovers the key from an offset residue at any
fixed time. This uses no bound on the chosen keys or on the elapsed time. -/
theorem eq_key {M m t η : Nat} {x k ζ : Fin M → Nat} (hm : m % 2 = 1)
    (hk : ∀ i, LeastKey m η (ζ i) (k i)) (hx : ∀ i, (x i + 2^t*ζ i) % m = 0)
    {i j : Fin M} (he : x i % m = x j % m) : k i = k j :=
  eq_key_pair hm (hk i) (hk j) (hx i) (hx j) he

/-- In particular all minimizers of `step b 0 (x i)` at a reserved pair
of rows share a single key. -/
theorem eq_key_of_step {M m t η : Nat} {x k ζ : Fin M → Nat} (hb : 2 ≤ b)
    (hd : m ∣ b-1) (hm : m % 2 = 1)
    (hk : ∀ i, LeastKey m η (ζ i) (k i)) (hx : ∀ i, (x i + 2^t*ζ i) % m = 0)
    {i j : Fin M} (he : step b 0 (x i) = step b 0 (x j)) : k i = k j := by
  apply eq_key hm hk hx
  apply odd_pow_two_cancel (t := 1) hm
  rw [Nat.pow_one, ← lead_step_mod hb hd, ← lead_step_mod hb hd, he]

end Classification.General
