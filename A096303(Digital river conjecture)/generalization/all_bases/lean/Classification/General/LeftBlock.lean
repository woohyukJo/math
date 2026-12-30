import Classification.General.Digits

/-!
Physical motion in the blocks immediately before a boundary, as used in
FiniteBridge §§1, 5 and EntranceChain §3. The signed quantities on the
right of the offset equations are evaluated in Int throughout.
-/

namespace Classification.General

/-- The first step from the complemented input and the subsequent row steps
in a block of width P² ending at Y. -/
structure LeftBlock (b e P Y H : Nat) (A : Int) : Prop where
  first : ∀ τ w z : Nat, 1 ≤ τ → τ < P → w < P →
    (z : Int) = (H : Int) - 1 - A - ↑(w + digits b w) - ↑(digits b τ) →
    step b e (Y - τ * P - 1 - w) = Y - (τ - 1) * P + z
  next : ∀ u y z : Nat, 1 ≤ u → u ≤ P → y < P →
    (z : Int) = (↑(y + digits b y) : Int) - A - ↑(digits b (u - 1)) →
    step b e (Y - u * P + y) = Y - (u - 1) * P + z

variable {b e h p V θ d0 : Nat} {A : Int}

/-- A fixed prefix contributes its digit sum to the external drift. -/
theorem step_digit_prefix (hb : 2 ≤ b) (e p k y : Nat) (hy : y < b ^ k) :
    step b e (p * b ^ k + y) = p * b ^ k + step b (e + digits b p) y := by
  unfold step
  rw [digits_prefix hb p k y hy]
  omega

/-- Complement the final k digits after borrowing from a positive prefix. -/
theorem digits_before_boundary (hb : 2 ≤ b) (hp : 0 < p) (k δ : Nat) (hδ : δ < b ^ k) :
    digits b (p * b ^ k - 1 - δ) + digits b δ = digits b (p - 1) + (b - 1) * k := by
  have heq : p * b ^ k = (p - 1) * b ^ k + b ^ k := by
    rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
  have hsplit : p * b ^ k - 1 - δ = (p - 1) * b ^ k + (b ^ k - 1 - δ) := by omega
  rw [hsplit, digits_prefix hb _ k _ (by omega), Nat.add_assoc, digits_complement hb k δ hδ]

/-- In the final square block the two fields are complemented independently. -/
theorem digits_left_first (hb : 2 ≤ b) (hp : 0 < p) {τ w : Nat}
    (hτ : τ < b ^ h) (hw : w < b ^ h) :
    digits b (p * b ^ (h+h) - τ * b ^ h - 1 - w) + digits b τ + digits b w =
      digits b (p - 1) + (b - 1) * h + (b - 1) * h := by
  have hbound : τ * b ^ h + w < b ^ (h+h) := by
    have hle := Nat.mul_le_mul_right (b ^ h) hτ
    rw [Nat.succ_mul] at hle
    rw [Nat.pow_add]
    omega
  have hd := digits_before_boundary hb hp _ _ hbound
  rw [digits_prefix hb τ h w hw, Nat.mul_add] at hd
  rw [show p * b ^ (h+h) - τ * b ^ h - 1 - w =
            p * b ^ (h+h) - 1 - (τ * b ^ h + w) by omega]
  omega

/-- The next row uses a complemented row index and an ordinary low field. -/
theorem digits_left_next (hb : 2 ≤ b) (hp : 0 < p) {u y : Nat}
    (hu : 1 ≤ u) (hup : u ≤ b ^ h) (hy : y < b ^ h) :
    digits b (p * b ^ (h+h) - u * b ^ h + y) + digits b (u - 1) =
      digits b (p - 1) + (b - 1) * h + digits b y := by
  have hwidth := Nat.le_mul_of_pos_left (b ^ (h+h)) hp
  have hle : u * b ^ h ≤ b ^ (h+h) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ hup
  have hd := digits_left_first hb hp (h := h) (τ := u - 1) (w := b ^ h - 1 - y)
    (by omega) (by omega)
  have hm := Nat.le_mul_of_pos_left (b ^ h) hu
  have heq : p * b ^ (h+h) - (u - 1) * b ^ h - 1 - (b ^ h - 1 - y) =
      p * b ^ (h+h) - u * b ^ h + y := by
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  rw [heq] at hd
  have hc := digits_complement hb h y hy
  omega

/-- Build both physical step identities from the drift in the preceding block. -/
theorem LeftBlock.of_drift (hb : 2 ≤ b) (hp : 0 < p)
    (drift : (e : Int) + ↑(digits b (p - 1)) + ↑((b - 1) * h) + A = ↑(b ^ h : Nat)) :
    LeftBlock b e (b ^ h) (p * b ^ (h+h)) ((b - 1) * h) A := by
  have hwidth : b ^ h * b ^ h ≤ p * b ^ (h+h) := by
    rw [← Nat.pow_add]
    exact Nat.le_mul_of_pos_left _ hp
  constructor
  · intro τ w z hτ hτp hw hz
    have hd := digits_left_first hb hp hτp hw
    have hle := Nat.mul_le_mul_right (b ^ h) hτp
    rw [Nat.succ_mul] at hle
    have hm := Nat.le_mul_of_pos_left (b ^ h) hτ
    unfold step
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  · intro u y z hu hup hy hz
    have hd := digits_left_next hb hp hu hup hy
    have hle := Nat.mul_le_mul_right (b ^ h) hup
    have hm := Nat.le_mul_of_pos_left (b ^ h) hu
    unfold step
    rw [Nat.sub_mul, Nat.one_mul]
    omega

/- The last digit of V is nonzero, so decrementing it loses exactly one. -/
private theorem digits_decrement (hb : 2 ≤ b) (hn : ¬ b ∣ V) :
    digits b (V - 1) + 1 = digits b V := by
  have hpos := Nat.emod_pos_of_not_dvd hn
  have hlt := Nat.mod_lt V (by omega : 0 < b)
  have heq := Nat.div_add_mod V b
  rw [show V - 1 = b * (V / b) + (V % b - 1) by omega,
      digits_digit hb _ _ (by omega), digits_eq hb V]
  omega

/-- In block j the prefix contribution drops by exactly j from its final value. -/
theorem digits_block_drift (hb : 2 ≤ b) (hV : 0 < V) (hn : ¬ b ∣ V) (hθ : 0 < θ)
    {j : Nat} (hj : j < b) :
    digits b (V * b ^ θ - 1 - j) + 1 + j = digits b V + (b - 1) * θ := by
  have hle : b ≤ b ^ θ := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ θ from hθ)
  have hd := digits_before_boundary hb hV θ j (Nat.lt_of_lt_of_le hj hle)
  rw [digits_small hb j hj] at hd
  have hv := digits_decrement hb hn
  omega

/-- All b consecutive square blocks before the boundary have the specified
drifts. The signed coefficient for the block j places earlier is A + j. -/
theorem left_block_at (hb : 2 ≤ b) (hV : 0 < V) (hn : ¬ b ∣ V)
    (hd : e + digits b V = d0) (hθ : 0 < θ)
    (balance : (d0 : Int) + ↑((b - 1) * θ) + ↑((b - 1) * h) + A = ↑(b ^ h : Nat) + 1)
    {j : Nat} (hj : j < b) :
    LeftBlock b e (b ^ h) (V * b ^ θ * b ^ (h+h) - j * b ^ (h+h))
      ((b - 1) * h) (A + j) := by
  have hle : b ≤ b ^ θ := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ θ from hθ)
  have hp := Nat.le_mul_of_pos_left (b ^ θ) hV
  rw [← Nat.sub_mul]
  apply LeftBlock.of_drift hb (by omega)
  have hs := digits_block_drift hb hV hn hθ hj
  rw [show V * b ^ θ - j - 1 = V * b ^ θ - 1 - j by omega]
  omega

/-- On every input inside the square block the physical step is a local
step with effective drift P - H - A - j. -/
theorem square_block_step (hb : 2 ≤ b) (hV : 0 < V) (hn : ¬ b ∣ V)
    (hd : e + digits b V = d0) (hθ : 0 < θ)
    (balance : (d0 : Int) + ↑((b - 1) * θ) + ↑((b - 1) * h) + A = ↑(b ^ h : Nat) + 1)
    {j : Nat} (hj : j < b) :
    ∃ d : Nat, (d : Int) = ↑(b ^ h : Nat) - ↑((b - 1) * h) - A - ↑j ∧
      ∀ x : Nat, x < b ^ (h+h) →
        step b e (V * b ^ θ * b ^ (h+h) - (j+1) * b ^ (h+h) + x) =
          V * b ^ θ * b ^ (h+h) - (j+1) * b ^ (h+h) + step b d x := by
  refine ⟨e + digits b (V * b ^ θ - (j+1)), ?_, ?_⟩
  · have hs := digits_block_drift hb hV hn hθ hj
    rw [show V * b ^ θ - (j+1) = V * b ^ θ - 1 - j by omega]
    omega
  · intro x hx
    rw [← Nat.sub_mul]
    exact step_digit_prefix hb e _ _ x hx

/-- The last block of the chain, where the bridge starts. -/
theorem left_block (hb : 2 ≤ b) (hV : 0 < V) (hn : ¬ b ∣ V)
    (hd : e + digits b V = d0) (hθ : 0 < θ)
    (balance : (d0 : Int) + ↑((b - 1) * θ) + ↑((b - 1) * h) + A = ↑(b ^ h : Nat) + 1) :
    LeftBlock b e (b ^ h) (V * b ^ θ * b ^ (h+h)) ((b - 1) * h) A := by
  simpa using left_block_at hb hV hn hd hθ balance (j := 0) (by omega)

/-- The whole low field above Y has the new drift d0. -/
theorem right_block_step (hb : 2 ≤ b) (hd : e + digits b V = d0)
    {y : Nat} (hy : y < b ^ (h+h+θ)) :
    step b e (V * b ^ θ * b ^ (h+h) + y) = V * b ^ θ * b ^ (h+h) + step b d0 y := by
  have heq : V * b ^ θ * b ^ (h+h) = V * b ^ (h+h+θ) := by
    rw [Nat.pow_add b (h+h) θ, Nat.mul_assoc, Nat.mul_comm (b ^ θ)]
  rw [heq, step_digit_prefix hb e V _ _ hy, hd]

/-- The digit sum is bounded by the capacity of its field. -/
theorem digits_power_bound (hb : 2 ≤ b) {k x : Nat} (hx : x < b ^ k) :
    digits b x ≤ (b - 1) * k := by
  have := digits_complement hb k x hx
  omega

private theorem append_one_lt (hb : 2 ≤ b) {n x : Nat} (hx : x < b ^ n) :
    b * x + 1 < b ^ (n + 1) := by
  have h := Nat.mul_le_mul_left b hx
  rw [Nat.mul_succ] at h
  rw [Nat.pow_succ, Nat.mul_comm (b ^ n)]
  omega

/- Successively append a one. -/
private theorem ones_digits (hb : 2 ≤ b) (n : Nat) :
    ∃ x : Nat, digits b x = n ∧ x < b ^ n := by
  induction n with
  | zero => exact ⟨0, digits_zero b, Nat.zero_lt_one⟩
  | succ n ih =>
    obtain ⟨x, hx, hsmall⟩ := ih
    exact ⟨b * x + 1, by rw [digits_digit hb _ _ hb, hx], append_one_lt hb hsmall⟩

/-- The prefix of ones can be chosen with at most d0 digits. -/
theorem choose_block_prefix_small (hb : 2 ≤ b) (hd : e < d0) :
    ∃ V : Nat, 0 < V ∧ ¬ b ∣ V ∧ e + digits b V = d0 ∧ V < b ^ d0 := by
  obtain ⟨x, hx, hsmall⟩ := ones_digits hb (d0 - e - 1)
  refine ⟨b * x + 1, by omega, ?_, ?_, ?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    omega
  · rw [digits_digit hb _ _ hb, hx]
    omega
  · exact Nat.lt_of_lt_of_le (append_one_lt hb hsmall)
      (Nat.pow_le_pow_right (by omega) (by omega))

/-- The positive increment d0 - e is realized by a prefix ending in one. -/
theorem choose_block_prefix (hb : 2 ≤ b) (hd : e < d0) :
    ∃ V : Nat, 0 < V ∧ ¬ b ∣ V ∧ e + digits b V = d0 := by
  obtain ⟨V, hV, hn, hv, _⟩ := choose_block_prefix_small hb hd
  exact ⟨V, hV, hn, hv⟩

/- For h > 0, h ≤ b^(h-1) gives enough room for the entire linear term. -/
theorem pow_margin (hb : 2 ≤ b) (hh : 0 < h) : (b - 1) * h + h ≤ b ^ h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rw [← Nat.succ_mul, show (b - 1).succ = b by omega, Nat.pow_succ, Nat.mul_comm b]
  exact Nat.mul_le_mul_right b (pow_grows hb k)

/-- The congruence makes the required padding integral. The explicit height
threshold ensures at least one padding digit even for signed A. -/
theorem choose_block_padding (hb : 2 ≤ b)
    (ok : ((d0 : Int) + A) % ↑(b - 1 : Nat) = 2 % ↑(b - 1 : Nat))
    (h : Nat) (large : d0 + A.toNat < h) :
    ∃ θ : Nat, 0 < θ ∧
      (d0 : Int) + ↑((b - 1) * θ) + ↑((b - 1) * h) + A = ↑(b ^ h : Nat) + 1 := by
  let D := b - 1
  let t : Int := ↑(b ^ h : Nat) + 1 - (↑d0 + A) - ↑(D * h)
  have hpow : (↑(b ^ h : Nat) : Int) % ↑D = 1 % ↑D := by
    have hmod := digits_mod hb (1 * b ^ h)
    rw [digits_shift hb, digits_small hb 1 hb, Nat.one_mul] at hmod
    have hcast := congrArg (fun x : Nat => (x : Int)) hmod.symm
    dsimp only at hcast
    rw [Int.ofNat_emod, Int.ofNat_emod] at hcast
    exact hcast
  have heq : (↑(b ^ h : Nat) + 1 : Int) % ↑D = (↑d0 + A) % ↑D := by
    rw [← Int.emod_add_emod, hpow, Int.emod_add_emod, show (1 : Int) + 1 = 2 by omega, ok]
  have ht : 0 < t := by
    have hle := pow_margin hb (by omega : 0 < h)
    unfold t D
    omega
  have hdiv : (D : Int) ∣ t :=
    Int.dvd_sub (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq))
      (Int.ofNat_dvd.mpr (Nat.dvd_mul_right D h))
  have hnat : D ∣ t.toNat := Int.ofNat_dvd.mp (by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ t)]
    exact hdiv)
  obtain ⟨θ, hθ⟩ := hnat
  refine ⟨θ, Nat.pos_of_mul_pos_left (a := D) (by rw [← hθ]; omega), ?_⟩
  unfold t D at ht hθ
  omega

/-- For every sufficiently large h, choose the common boundary and obtain
the bridge identities, the earlier chain of b blocks and the right-hand step. -/
theorem choose_left_block (hb : 2 ≤ b) (hd : e < d0)
    (ok : ((d0 : Int) + A) % ↑(b - 1 : Nat) = 2 % ↑(b - 1 : Nat))
    (h : Nat) (large : d0 + A.toNat < h) :
    ∃ Y θ : Nat, 0 < θ ∧ b * b ^ (h+h) ≤ Y ∧
      LeftBlock b e (b ^ h) Y ((b - 1) * h) A ∧
      (∀ j : Nat, j < b → LeftBlock b e (b ^ h) (Y - j * b ^ (h+h))
        ((b - 1) * h) (A + j)) ∧
      (∀ y : Nat, y < b ^ (h+h+θ) → step b e (Y + y) = Y + step b d0 y) := by
  obtain ⟨V, hV, hn, hv⟩ := choose_block_prefix hb hd
  obtain ⟨θ, hθ, balance⟩ := choose_block_padding hb ok h large
  refine ⟨V * b ^ θ * b ^ (h+h), θ, hθ, ?_, left_block hb hV hn hv hθ balance,
    fun _ hj => left_block_at hb hV hn hv hθ balance hj, fun _ hy => right_block_step hb hv hy⟩
  have hle : b ≤ b ^ θ := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ θ from hθ)
  exact Nat.mul_le_mul_right _ (Nat.le_trans hle (Nat.le_mul_of_pos_left _ hV))

end Classification.General
