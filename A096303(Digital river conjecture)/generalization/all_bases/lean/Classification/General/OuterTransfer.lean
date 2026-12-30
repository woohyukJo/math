import Classification.General.EarlyRectangle

/-!
FastPlacement §4. Transfer the early inputs of the outer square to a
short interval of full rows in a fast cell. The error budget B is an
integer, and the local and outer coefficients may have either sign.
-/

namespace Classification.General

variable {b e P Y H Z S Q d i x B n τ w : Nat} {A C : Int}

theorem digits_le_value (hb : 2 ≤ b) (w : Nat) : digits b w ≤ w := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases hz : w = 0
    · rw [hz, digits_zero]
      exact Nat.le_refl _
    have hd := ih (w / b) (Nat.div_lt_self (by omega) hb)
    have hq := Nat.le_mul_of_pos_left (w / b) (by omega : 0 < b)
    have he := Nat.div_add_mod w b
    rw [digits_eq hb w]
    omega

/- An input below Q*S has at most 2n digits. A remaining lead below S
has at most n digits. Compare the next displacement with one row S. -/
private theorem outer_step_error (hb : 2 ≤ b) (hS : S = b ^ n) (hQ : Q ≤ S)
    (cell : ∀ z : Nat, z < Q*S →
      (digits b (Z+z) : Int) + ↑d = ↑S - ↑((b-1)*n) - A + ↑(digits b z))
    (large : A.natAbs + C.natAbs + d ≤ n) {z u : Nat} (hz : z < Q*S) (hu : u < S) :
    let δ := (digits b (Z+z) : Int) - C - ↑(digits b u) - ↑S
    (-(↑((2*(b-1)+1)*n) : Int) ≤ δ ∧ δ ≤ ↑((2*(b-1)+1)*n)) := by
  have hzz : z < b ^ (n+n) := by
    rw [Nat.pow_add, ← hS]
    exact Nat.lt_of_lt_of_le hz (Nat.mul_le_mul_right S hQ)
  have hdz := digits_power_bound hb hzz
  rw [Nat.mul_add] at hdz
  have hdu := digits_power_bound hb (show u < b ^ n by rw [← hS]; exact hu)
  have hd := cell z hz
  have hA : -A ≤ (A.natAbs : Int) := by simpa using (Int.le_natAbs (a := -A))
  have hC : -C ≤ (C.natAbs : Int) := by simpa using (Int.le_natAbs (a := -C))
  have ha := Int.le_natAbs (a := A)
  have hc := Int.le_natAbs (a := C)
  dsimp only
  rw [Nat.succ_mul, Nat.mul_assoc 2]
  omega

/-- After the first move and t further row moves, the new offset differs
from x by at most the initial error plus t individual errors. No use of
the digit formula is made outside its interval of validity. -/
theorem outer_transfer_rows (hb : 2 ≤ b) (outer : LeftBlock b e P Y H C)
    (hS : S = b ^ n) (hQ : Q ≤ S)
    (cell : ∀ z : Nat, z < Q*S →
      (digits b (Z+z) : Int) + ↑d = ↑S - ↑((b-1)*n) - A + ↑(digits b z))
    (top : Z + Q*S < P) (height : H = Z + i*S + x)
    (xlow : 3*B ≤ x) (xhigh : x ≤ 4*B) (width : 5*B < S)
    (lead : 1 ≤ τ) (hτ : τ < S) (rows : i + τ ≤ Q)
    (large : A.natAbs + C.natAbs + d ≤ n)
    (budget : 1 + C.natAbs + 2*w + τ + (τ-1)*((2*(b-1)+1)*n) ≤ B)
    (t : Nat) (ht : t < τ) :
    ∃ y : Nat, 2*B ≤ y ∧ y ≤ 5*B ∧
      term b e (Y - τ*P - 1 - w) (t+1) =
        Y - (τ-1-t)*P + (Z + ((i+t)*S + y)) := by
  let F := 1 + C.natAbs + 2*w + τ
  let L := (2*(b-1)+1)*n
  change F + (τ-1)*L ≤ B at budget
  have allowance (k : Nat) (hk : k < τ) : F + k*L ≤ B :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right L (by omega : k ≤ τ-1)) F) budget
  have hsp : S < P := by
    have := Nat.le_mul_of_pos_left S (by omega : 0 < Q)
    omega
  have run (k : Nat) (hk : k < τ) :
      ∃ y : Nat, y ≤ x + (F + k*L) ∧ x ≤ y + (F + k*L) ∧
        term b e (Y - τ*P - 1 - w) (k+1) =
          Y - (τ-1-k)*P + (Z + ((i+k)*S + y)) := by
    induction k with
    | zero =>
      let z := (x : Int) - 1 - C - ↑(w + digits b w) - ↑(digits b τ)
      have hw := digits_le_value hb w
      have ht' := digits_le_value hb τ
      have hc := Int.le_natAbs (a := C)
      have hC : -C ≤ (C.natAbs : Int) := by simpa using (Int.le_natAbs (a := -C))
      have hz : 0 ≤ z ∧ z ≤ ↑x + ↑F ∧ ↑x ≤ z + ↑F := by
        unfold z
        unfold F at *
        omega
      have hnat := Int.toNat_of_nonneg hz.1
      refine ⟨z.toNat, by rw [Nat.zero_mul]; omega, by rw [Nat.zero_mul]; omega, ?_⟩
      rw [term, term, Nat.sub_zero, Nat.add_zero i]
      apply outer.first _ _ _ lead (by omega) (by unfold F at budget; omega)
      unfold z at hnat ⊢
      omega
    | succ k ih =>
      obtain ⟨y, hlo, hhi, move⟩ := ih (by omega)
      have room := allowance (k+1) hk
      rw [Nat.succ_mul] at room
      let z := (i+k)*S + y
      let u := τ-1-k
      have hz : z < Q*S := by
        have hrow := Nat.mul_le_mul_right S (by omega : i+k+1 ≤ Q)
        rw [Nat.succ_mul] at hrow
        unfold z
        omega
      have hu : 1 ≤ u := by unfold u; omega
      let δ := (digits b (Z+z) : Int) - C - ↑(digits b (u-1)) - ↑S
      have herr : -(L : Int) ≤ δ ∧ δ ≤ ↑L :=
        outer_step_error hb hS hQ cell large hz (by unfold u; omega : u-1 < S)
      let y' := ((y : Int) + δ).toNat
      have hy' : (y' : Int) = ↑y + δ := Int.toNat_of_nonneg (by omega)
      rw [Nat.succ_mul k L]
      refine ⟨y', by omega, by omega, ?_⟩
      rw [term, move, show τ-1-(k+1) = u-1 by unfold u; omega]
      apply outer.next u (Z+z) _ hu (by unfold u; omega) (by omega)
      rw [← Nat.add_assoc i, Nat.succ_mul]
      unfold δ at hy'
      unfold z at *
      omega
  obtain ⟨y, hlo, hhi, move⟩ := run t ht
  have := allowance t ht
  exact ⟨y, by omega, by omega, move⟩

/-- The outer lead disappears after exactly τ physical steps. -/
theorem outer_transfer (hb : 2 ≤ b) (outer : LeftBlock b e P Y H C)
    (hS : S = b ^ n) (hQ : Q ≤ S)
    (cell : ∀ z : Nat, z < Q*S →
      (digits b (Z+z) : Int) + ↑d = ↑S - ↑((b-1)*n) - A + ↑(digits b z))
    (top : Z + Q*S < P) (height : H = Z + i*S + x)
    (xlow : 3*B ≤ x) (xhigh : x ≤ 4*B) (width : 5*B < S)
    (lead : 1 ≤ τ) (hτ : τ < S) (rows : i + τ ≤ Q)
    (large : A.natAbs + C.natAbs + d ≤ n)
    (budget : 1 + C.natAbs + 2*w + τ + (τ-1)*((2*(b-1)+1)*n) ≤ B) :
    ∃ x' : Nat, 2*B ≤ x' ∧ x' ≤ 5*B ∧
      term b e (Y - τ*P - 1 - w) τ = Y + Z + (i+τ-1)*S + x' := by
  obtain ⟨y, hlo, hhi, h⟩ := outer_transfer_rows hb outer hS hQ cell top height
    xlow xhigh width lead hτ rows large budget (τ-1) (by omega)
  refine ⟨y, hlo, hhi, ?_⟩
  simpa only [Nat.sub_add_cancel lead, Nat.sub_self, Nat.zero_mul, Nat.sub_zero,
    show i+(τ-1) = i+τ-1 by omega, Nat.add_assoc] using h

variable {r m j c x' : Nat}

/-- The chosen outer prefix represents the new drift modulo every divisor
of the digit modulus. -/
theorem outer_prefix_phase (hb : 2 ≤ b) (hd : m ∣ b-1) {V θ : Nat}
    (form : Y = V * b ^ θ * b ^ (r+r)) (hv : e + digits b V = d) :
    (Y + e) % m = d % m := by
  have heq : digits b Y + e = d := by
    rw [form, digits_shift hb, digits_shift hb, Nat.add_comm, hv]
  rw [← heq, ← Nat.mod_add_mod (digits b Y), ← Nat.mod_mod_of_dvd (digits b Y) hd,
      digits_mod hb, Nat.mod_mod_of_dvd _ hd, Nat.mod_add_mod]

theorem BridgeBoundary.prefix_phase (outer : BridgeBoundary b e d r Y C)
    (hb : 2 ≤ b) (hd : m ∣ b-1) : (Y + e) % m = d % m := by
  obtain ⟨_, _, _, _, hv, _, form, _⟩ := outer.form
  exact outer_prefix_phase hb hd form hv

/-- Remove the two prefixes from the final position. The two drift
congruences can be supplied independently of the transfer estimate. -/
theorem outer_shifted (hb : 2 ≤ b) (hd : m ∣ b-1) {s t : Nat}
    (prefixPhase : (Y + e) % m = d % m) (cellPhase : (Z + d) % m = c % m)
    (move : term b e s t = Y + Z + j*S + x') :
    (j*S + x' + c) % m = 2^t * (s + e) % m := by
  have hs : (term b e s t + e) % m = 2^t * (s + e) % m := by
    rw [← Nat.mod_mod_of_dvd _ hd, shifted hb, Nat.mod_mod_of_dvd _ hd]
  rw [move, show Y + Z + j*S + x' + e = Z + (Y + e) + (j*S + x') by omega,
      ← Nat.mod_add_mod, ← Nat.add_mod_mod Z, prefixPhase, Nat.add_mod_mod,
      cellPhase, Nat.mod_add_mod, Nat.add_comm c] at hs
  exact hs

/-- The cell phase is exactly the outer entry phase doubled τ times.
In particular the transfer preserves its doubling cycle. -/
theorem outer_transfer_phase (hb : 2 ≤ b) (hd : m ∣ b-1) (hm : 0 < m)
    (square : FreeSquare b e r Y C) (ht : τ < b^r) (hw : w < b^r)
    (prefixPhase : (Y + e) % m = d % m) (cellPhase : (Z + d) % m = c % m)
    (move : term b e (Y - τ*b^r - 1 - w) τ = Y + Z + j*S + x') :
    (j*S + x' + c) % m = 2^τ * entryPhase m C τ w % m := by
  rw [outer_shifted hb hd prefixPhase cellPhase move, ← Nat.mul_mod_mod,
      square.entry hb hd hm ht hw, Nat.mul_mod_mod]

/-- An odd modulus also ensures that a nonzero label remains nonzero. -/
theorem outer_transfer_label (hm : m % 2 = 1)
    (phase : (j*S + x' + c) % m = 2^τ * entryPhase m C τ w % m) :
    SameCycle m (entryPhase m C τ w) (j*S + x' + c) ∧
    ((j*S + x' + c) % m = 0 ↔ entryPhase m C τ w % m = 0) := by
  have hg : Nat.gcd m 2 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec 2 m, hm, Nat.gcd_one_left]
  refine ⟨SameCycle.of_power phase.symm, ?_⟩
  rw [phase, ← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero,
      ← Nat.dvd_gcd_mul_iff_dvd_mul, Nat.gcd_pow_right_of_gcd_eq_one hg, Nat.one_mul]

end Classification.General
