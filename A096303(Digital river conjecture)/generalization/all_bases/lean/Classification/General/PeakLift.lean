import Classification.General.PeakLiftBlocks
import Classification.General.PrefixWindow

/-!
Lift the bounded-start input of ShortCarry §1 to all exact portions.
An entry below b^p uses pivot b^(p+20). The fixed extra digits allow
the induction to use just one third of the remaining digits for the
next entry size. The resulting linear constant is deliberately coarse.
-/

namespace Classification.General.Matched

namespace PeakLift

variable {b p k j F : Nat} {a : Int} {allow : Int → Prop}

private theorem linear_digits (hb : 11 ≤ b) (n : Nat) : 3*n+82 ≤ b^(n+2) := by
  induction n with
  | zero =>
    rw [Nat.zero_add, Nat.pow_two]
    have := Nat.mul_le_mul hb hb
    omega
  | succ n ih =>
    have := Nat.mul_le_mul_left (b^(n+2)) (by omega : 2 ≤ b)
    rw [show n.succ+2 = n+2+1 by omega, Nat.pow_succ]
    omega

/-- The crossing allowance fits in k digits. For p below 60 only
three digits are needed, and the small-pivot hypothesis applies. -/
private theorem allowance (hb : 11 ≤ b) (p : Nat) :
    (b-1)*(p+20)+1 ≤ b^((p-60)/3+3) := by
  let n := (p-60)/3
  have hp : p+20 ≤ 3*n+82 := by unfold n; omega
  have hle : (b-1)*(p+20)+1 ≤ b*(p+20) := by
    have := Nat.le_mul_of_pos_left (p+20) (by omega : 0 < b)
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  rw [Nat.pow_succ']
  exact Nat.le_trans hle (Nat.mul_le_mul_left _ (Nat.le_trans hp (linear_digits hb n)))

private theorem small_space (hb : 11 ≤ b) : b^3 ≤ b^6/4 := by
  have h : b ≤ b^3 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 3)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  calc
    _ ≤ b^3*b^3 := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (Nat.pow_add b 3 3).symm

private theorem first_room (hb : 11 ≤ b) (cost : F ≤ b^k) (room : j+k < p+20) :
    b^p + b^j * F < b^(p+20) := by
  have hp : 0 < b := by omega
  have h1 := Nat.pow_le_pow_right hp (by omega : p ≤ p+19)
  have h2 : b^j * F ≤ b^(p+19) := by
    apply Nat.le_trans (Nat.mul_le_mul_left (b^j) cost)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right hp (by omega)
  have strict := Nat.mul_lt_mul_of_pos_right (by omega : 2 < b)
    (Nat.pow_pos hp : 0 < b^(p+19))
  rw [Nat.two_mul, ← Nat.pow_succ'] at strict
  exact Nat.lt_of_le_of_lt (Nat.add_le_add h1 h2) strict

private theorem extra_digit (hb : 11 ≤ b) (n : Nat) : 2*b^n ≤ b^(n+1) := by
  rw [Nat.pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

/-- The induction runs on the exponent of an upper bound for the entry.
The chosen clock block has 2e+1 digits, and therefore preserves every
phase group stable under shifts by multiples of b^8. -/
theorem bounded_power (hb : 11 ≤ b) (ha : a ≤ 1)
    (rotate : ∀ j, 8 ≤ j → Rotates (b^j) allow) (seed : SmallPeak b a allow) (p : Nat) :
    Bound b a allow (b^p) (2*b^(p+20)) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    let k := (p-60)/3+3
    let F := (b-1)*(p+20)+1
    have cost : F ≤ b^k := allowance hb p
    obtain ⟨e, large, room, bound⟩ :
        ∃ e : Nat, 7 ≤ e ∧ e+e+1+k < p+20 ∧ Bound b a allow F (b^e) := by
      by_cases small : p < 60
      · have hk : k = 3 := by unfold k; omega
        have lower : Bound b a allow (b^6/4) (2*b^6) := seed
        rw [hk] at cost
        exact ⟨7, Nat.le_refl _, by omega,
          lower.weaken (Nat.le_trans cost (small_space hb)) (extra_digit hb 6)⟩
      · have lt : k < p := by unfold k; omega
        have lower : Bound b a allow (b^k) (2*b^(k+20)) := @ih k lt
        exact ⟨k+20+1, by omega, by unfold k; omega,
          lower.weaken cost (extra_digit hb (k+20))⟩
    intro c phase lo hi x hc le seg ok tags init
    exact promote (by omega : 3 ≤ b) ha (by omega : e ≤ p+20) (Nat.le_refl F)
      (Nat.le_refl (e+e+1)) (first_room hb cost room) bound (rotate _ (by omega))
      hc le seg ok tags init

end PeakLift

variable {b g : Nat} {a : Int} {allow : Int → Prop} {row : Obstruction.Row}

/-- A single linear constant works simultaneously for all lower coefficients
and all starting clocks, including zero-height starts. -/
theorem SmallPeak.linear (seed : SmallPeak b a allow) (hb : 11 ≤ b) (ha : a ≤ 1)
    (rotate : ∀ j, 8 ≤ j → Rotates (b^j) allow) :
    ∀ {c : Int}, c ≤ a → PeakAt b c (2*b^21) allow := by
  intro c hc phase lo hi x le seg ok tags
  obtain ⟨p, _, below, above⟩ := scaled_power_window (by omega : 2 ≤ b) Nat.zero_lt_one
    (by rw [Nat.one_mul, Nat.pow_zero]; omega : 1*b^0 ≤ x lo+1)
  rw [Nat.one_mul] at below above
  have peak := PeakLift.bounded_power hb ha rotate seed (p+1) hc le seg ok tags
    (by omega : x lo ≤ b^(p+1))
  apply Nat.le_trans (Nat.le_of_lt peak)
  rw [show p+1+20 = 21+p by omega, Nat.pow_add b 21 p, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ below

/-- Finite-peak input on one checked row group. The only remaining
bounded-start obligation is exactly SmallPeak. -/
theorem peak_of_small (hr : row ∈ Obstruction.rows) (ha : a ≤ 1)
    (seed : SmallPeak row.b a (Group row g)) :
    ∃ K : Nat, PeakAt row.b a K (Group row g) :=
  ⟨2*row.b^21, seed.linear (Obstruction.row_radix hr).1 ha
    (fun _ hj => rotates_group hr hj g) (Int.le_refl _)⟩

end Classification.General.Matched
