import Classification.General.LeftBlock

/-!
Realize the decreasing recurrence of FiniteBridge (5) as actual iterations
at the external drift. The physical placement is common to all entries.
Each entry has its own signed sequence, including a negative last value.
-/

namespace Classification.General

/-- The data fixed by the second interpolation and the height choice. -/
structure BridgePlacement (b e P Y H d0 d Λ U X W v R n Z l : Nat)
    (A : Int) (T : Nat → Int) : Prop where
  base : 2 ≤ b
  left : LeftBlock b e P Y H A
  right : ∀ z : Nat, z < P → step b e (Y + z) = Y + step b d0 z
  shift : X = U * b ^ Λ
  positive : 0 < U
  unit : ¬ b ∣ U
  drift : digits b U + d0 = d
  height : H + n * W + R = X
  balance : d + (b - 1) * Λ = W + v + 1
  width : W = Z * b ^ l
  room : X + b ^ Λ < P
  gap : n * W + b ^ l < b ^ Λ
  sums : ∀ j : Nat, 1 ≤ j → j ≤ n → (digits b (j * Z) : Int) = ↑v + T j

/-- One entry of the decreasing construction. Only inputs at positive
indices are required to be nonnegative. -/
structure DecreasingCertificate (b d0 R τ w n a V y : Nat) (A : Int)
    (r T : Nat → Int) : Prop where
  lead : 1 ≤ τ
  length : τ ≤ n
  start : r n = ↑R + A + ↑(step b 0 w) + ↑(digits b τ)
  finish : r 0 = -↑(a * V) - 1 - ↑y
  nonneg : ∀ j : Nat, 1 ≤ j → j ≤ n → 0 ≤ r j
  update : ∀ j : Nat, 1 ≤ j → j ≤ n →
    r (j - 1) = ↑(step b 0 (r j).toNat) + T j +
      (if n - j + 2 ≤ τ then (d0 : Int) + A + ↑(digits b (τ - 2 - (n - j))) else 0)

variable {b e P Y H d0 d Λ U X W v R τ w n a V y Z l : Nat}
  {A : Int} {r T : Nat → Int}

/-- Past the boundary Y + X the drift is d. Monotonicity of the iterates
lets us use just the final bound on the low field. -/
theorem term_post_block (hb : 2 ≤ b)
    (right : ∀ z : Nat, z < P → step b e (Y + z) = Y + step b d0 z)
    (shift : X = U * b ^ Λ) (drift : digits b U + d0 = d) (room : X + b ^ Λ < P)
    {x t : Nat} (small : term b d x t < b ^ Λ) :
    term b e (Y + X + x) t = Y + X + term b d x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlo : term b d x t < b ^ Λ := by
      rw [term, step] at small
      omega
    have hs : step b d0 (X + term b d x t) = X + step b d (term b d x t) := by
      rw [shift, step_digit_prefix hb _ _ _ _ hlo, Nat.add_comm d0, drift]
    rw [term, ih hlo, Nat.add_assoc Y X, right _ (by omega), hs, ← Nat.add_assoc, term]

/- Borrow from the nonzero units digit of U to complement all Λ low digits. -/
private theorem digits_under_shift (hb : 2 ≤ b) (hU : 0 < U) (hn : ¬ b ∣ U)
    (hΛ : 0 < Λ) {p : Nat} (hp : p < b ^ Λ) :
    digits b (U * b ^ Λ - 1 - p) + digits b p + 1 = digits b U + (b - 1) * Λ := by
  have h1 := digits_before_boundary hb hU Λ p hp
  have h0 := digits_before_boundary hb hU Λ 0 (by omega)
  have hd := digits_block_drift hb hU hn hΛ (j := 0) (by omega)
  simp only [Nat.sub_zero, Nat.add_zero, digits_zero] at h0 hd
  omega

/- Subtract in Int, so the formula also covers the negative value r 0. -/
private def mirror (X W : Nat) (r : Nat → Int) (j : Nat) : Nat :=
  ((X : Int) - 1 - ↑(j * W) - r j).toNat

section Decreasing

variable (B : BridgePlacement b e P Y H d0 d Λ U X W v R n Z l A T)
  (C : DecreasingCertificate b d0 R τ w n a V y A r T)
  (small : ∀ j : Nat, 1 ≤ j → j ≤ n → (r j).toNat < b ^ l)

include B C small

private theorem mirror_input {j : Nat} (hj : 1 ≤ j) (hn : j ≤ n) :
    j * W + (r j).toNat < b ^ Λ ∧
    mirror X W r j = X - 1 - (j * W + (r j).toNat) ∧
    mirror X W r j < P := by
  have hjw := Nat.mul_le_mul_right W hn
  have hgap := B.gap
  have hsmall := small j hj hn
  have hnon := C.nonneg j hj hn
  have hroom := B.room
  unfold mirror
  omega

private theorem mirror_cast {j : Nat} (hn : j ≤ n) :
    (mirror X W r j : Int) = (X : Int) - 1 - ↑(j * W) - r j := by
  unfold mirror
  apply Int.toNat_of_nonneg
  by_cases hj : j = 0
  · rw [hj, Nat.zero_mul, C.finish]
    omega
  · have hlow := (mirror_input B C small (by omega : 1 ≤ j) hn).1
    have hx : b ^ Λ ≤ X := by rw [B.shift]; exact Nat.le_mul_of_pos_left _ B.positive
    omega

private theorem mirror_digits {j : Nat} (hj : 1 ≤ j) (hn : j ≤ n) :
    (digits b (mirror X W r j) : Int) + ↑d0 + T j + ↑(digits b (r j).toNat) = ↑W := by
  obtain ⟨hp, hmir, _⟩ := mirror_input B C small hj hn
  have hΛ : 0 < Λ := by
    have hpow : 0 < b ^ l := Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one B.base)
    have hgap := B.gap
    cases Λ with
    | zero => rw [Nat.pow_zero] at hgap; omega
    | succ k => exact Nat.succ_pos k
  have hc := digits_under_shift B.base B.positive B.unit hΛ hp
  rw [← B.shift, ← hmir] at hc
  have heq : digits b (j * W + (r j).toNat) = digits b (j * Z) + digits b (r j).toNat := by
    rw [B.width, ← Nat.mul_assoc, digits_prefix B.base _ _ _ (small j hj hn)]
  rw [heq] at hc
  have hs := B.sums j hj hn
  have hd := B.drift
  have hbalance := B.balance
  omega

private theorem mirror_update {j : Nat} (hj : 1 ≤ j) (hn : j ≤ n) :
    (mirror X W r (j - 1) : Int) = ↑(step b d0 (mirror X W r j)) -
      (if n - j + 2 ≤ τ then (d0 : Int) + A + ↑(digits b (τ - 2 - (n - j))) else 0) := by
  have hprev := mirror_cast B C small (by omega : j - 1 ≤ n)
  have hnow := mirror_cast B C small hn
  have hd := mirror_digits B C small hj hn
  have hrec := C.update j hj hn
  have hnon := C.nonneg j hj hn
  have hW := Nat.le_mul_of_pos_left W hj
  rw [Nat.sub_mul, Nat.one_mul] at hprev
  unfold step at hrec ⊢
  omega

/- The positive lead uses the row step below Y. Once the lead vanishes
the correction term vanishes too, leaving exactly the right-hand step. -/
private theorem mirror_step (hτ : τ < P) {j : Nat} (hj : 1 ≤ j) (hn : j ≤ n) :
    step b e (Y - (τ - 1 - (n - j)) * P + mirror X W r j) =
      Y - (τ - 1 - (n - j + 1)) * P + mirror X W r (j - 1) := by
  have hmir := mirror_update B C small hj hn
  have hlo := (mirror_input B C small hj hn).2.2
  by_cases hlead : n - j + 2 ≤ τ
  · rw [if_pos hlead] at hmir
    rw [show τ - 1 - (n - j + 1) = τ - 1 - (n - j) - 1 by omega]
    apply B.left.next _ _ _ (by omega) (by omega) hlo
    rw [show τ - 1 - (n - j) - 1 = τ - 2 - (n - j) by omega]
    unfold step at hmir
    omega
  · rw [if_neg hlead] at hmir
    rw [show τ - 1 - (n - j) = 0 by omega, show τ - 1 - (n - j + 1) = 0 by omega,
        Nat.zero_mul, Nat.sub_zero, B.right _ hlo]
    omega

private theorem physical_rows (hτ : τ < P) (hw : w < P) {t : Nat} (ht : t ≤ n) :
    term b e (Y - τ * P - 1 - w) (t + 1) = Y - (τ - 1 - t) * P + mirror X W r (n - t) := by
  induction t with
  | zero =>
    rw [term, term, Nat.sub_zero, Nat.sub_zero]
    apply B.left.first _ _ _ C.lead hτ hw
    have hs := C.start
    have hh := B.height
    have hmir := mirror_cast B C small (Nat.le_refl n)
    unfold step at hs
    omega
  | succ t ih =>
    have hs := mirror_step B C small hτ (j := n - t) (by omega) (by omega)
    rw [show n - (n - t) = t by omega, Nat.sub_sub n t 1] at hs
    rw [term, ih (by omega)]
    exact hs

/-- The first physical step and the n decreasing rows end exactly at the
chosen input of the increasing construction. No bound on the output is
needed until a further step is taken. -/
theorem realize_decreasing (hτ : τ < P) (hw : w < P) :
    term b e (Y - τ * P - 1 - w) (n + 1) = Y + X + (a * V + y) := by
  have hrun := physical_rows B C small hτ hw (Nat.le_refl n)
  have hτn := C.length
  rw [Nat.sub_self, show τ - 1 - n = 0 by omega, Nat.zero_mul, Nat.sub_zero] at hrun
  have hmir := mirror_cast B C small (Nat.zero_le n)
  rw [Nat.zero_mul, C.finish] at hmir
  omega

end Decreasing

private theorem bridge_term_add (b e x u t : Nat) :
    term b e x (u + t) = term b e (term b e x u) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ, term, ih, term]

/-- Combine both parts of the bridge. A common endpoint for the internal
iterations gives a common physical endpoint after translation by Y + X. -/
theorem realize_bridge (B : BridgePlacement b e P Y H d0 d Λ U X W v R n Z l A T)
    (C : DecreasingCertificate b d0 R τ w n a V y A r T)
    (small : ∀ j : Nat, 1 ≤ j → j ≤ n → (r j).toNat < b ^ l)
    (hτ : τ < P) (hw : w < P) {t : Nat} (bound : term b d (a * V + y) t < b ^ Λ) :
    term b e (Y - τ * P - 1 - w) (n + 1 + t) = Y + X + term b d (a * V + y) t := by
  rw [bridge_term_add, realize_decreasing B C small hτ hw]
  exact term_post_block B.base B.right B.shift B.drift B.room bound

/-- With a common increasing endpoint at row 2J, every listed entry reaches
the same physical point at the time N + kᵢ in FiniteBridge (1). -/
theorem realize_bridge_table {M J K z : Nat} {τ w a y k : Fin M → Nat}
    {r : Fin M → Nat → Int}
    (B : BridgePlacement b e P Y H d0 d Λ U X W v R n Z l A T)
    (C : ∀ i, DecreasingCertificate b d0 R (τ i) (w i) n (a i) V (y i) A (r i) T)
    (small : ∀ i j, 1 ≤ j → j ≤ n → (r i j).toNat < b ^ l)
    (hτ : ∀ i, τ i < P) (hw : ∀ i, w i < P)
    (hK : K ≤ 2 * J) (rows : ∀ i, a i + k i = K)
    (merge : ∀ i, term b d (a i * V + y i) (2 * J - a i) = z) (bound : z < b ^ Λ) :
    ∀ i, term b e (Y - τ i * P - 1 - w i) (n + 1 + 2 * J - K + k i) = Y + X + z := by
  intro i
  have htime : n + 1 + 2 * J - K + k i = n + 1 + (2 * J - a i) := by
    have := rows i
    omega
  have hbnd : term b d (a i * V + y i) (2 * J - a i) < b ^ Λ := by
    rw [merge i]
    exact bound
  rw [htime, realize_bridge B (C i) (small i) (hτ i) (hw i) hbnd, merge i]

end Classification.General
