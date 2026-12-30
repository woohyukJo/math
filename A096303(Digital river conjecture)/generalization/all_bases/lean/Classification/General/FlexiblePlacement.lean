import Classification.General.Placement

/-!
Independent prefix choices for FastPlacement §3. Keep the interpolation
and all field lengths from an initial placement. A new height and two new
prefixes only have to satisfy the displayed digit and balance equations.
-/

namespace Classification.General

variable {b e h0 d0 R n d Λ W v Z l : Nat} {A : Int} {T : Nat → Int}

/-- Leave more than N units of digit sum for the second prefix. The
congruences in the seed do not depend on the lower bound used to choose d0. -/
theorem placement_seed_large (hb : 3 ≤ b) (e N : Nat) (A : Int) :
    ∃ d0 R : Nat, N < d0 - e ∧ PlacementSeed b e 1 0 d0 R A := by
  obtain ⟨d0, R, S⟩ := placement_seed hb (e + N) 1 0 Nat.zero_lt_one A
  have h := S.after
  exact ⟨d0, R, by omega, S.base, by omega, S.cost, S.initial, S.residue, S.padding, S.choose⟩

/-- Replace both prefixes, preserving the digit sums and the decreasing
row data. There is no bound on the number of digits of V. -/
theorem BridgePlacement.replace_prefixes {P Y H U₀ X : Nat}
    (B : BridgePlacement b e P Y H d0 d Λ U₀ X W v R n Z l A T)
    {h U V θ : Nat} (room : U * b ^ Λ + b ^ Λ < b ^ h)
    (height : (b - 1) * h + (n * W + R) = U * b ^ Λ)
    (hU : ¬ b ∣ U) (hs : digits b U = d - d0) (hV : 0 < V) (hn : ¬ b ∣ V)
    (hv : e + digits b V = d0) (hθ : 0 < θ)
    (balance : (d0 : Int) + ↑((b - 1) * θ) + ↑((b - 1) * h) + A = ↑(b ^ h : Nat) + 1) :
    BridgePlacement b e (b ^ h) (V * b ^ θ * b ^ (h+h)) ((b - 1) * h)
      d0 d Λ U (U * b ^ Λ) W v R n Z l A T := by
  have hp : 0 < U := Nat.pos_of_ne_zero (fun hz => hU (by rw [hz]; exact Nat.dvd_zero _))
  have hd : digits b U + d0 = d := by have := B.drift; omega
  refine ⟨B.base, left_block B.base hV hn hv hθ balance, ?_, rfl, hp, hU, hd,
    by rw [Nat.add_assoc, height], B.balance, B.width, room, B.gap, B.sums⟩
  intro z hz
  have hle : b ^ h ≤ b ^ (h+h+θ) :=
    Nat.pow_le_pow_right (Nat.lt_trans Nat.zero_lt_one B.base) (by omega)
  exact right_block_step B.base hv (Nat.lt_of_lt_of_le hz hle)

/-- Fix the inner fields before choosing either prefix. Every large enough
height with the stated equations works, with no further restriction on U
or V. In particular the cutoff is independent of both prefixes. -/
theorem PlacementSeed.prepare_free (S : PlacementSeed b e 1 h0 d0 R A) (n d : Nat)
    (large : d0 + 2 ≤ d) (hd : d % (b - 1) = 1) (T : Nat → Int)
    (mult : ∀ i, 0 < i → i ≤ n → ((b - 1 : Nat) : Int) ∣ T i)
    (same : ∀ i, 0 < i → b * i ≤ n → T (b * i) = T i) (N : Nat) :
    ∃ Λ W v Z l E : Nat, N < l ∧ N < Λ ∧ E = n * W + R ∧
      E % (b - 1) = (d - d0) % (b - 1) ∧
      ∃ H0 : Nat, ∀ h U V θ : Nat, H0 < h → (b - 1) * h + E = U * b ^ Λ →
        ¬ b ∣ U → digits b U = d - d0 → 0 < V → ¬ b ∣ V → e + digits b V = d0 →
        0 < θ → (d0 : Int) + ↑((b - 1) * θ) + ↑((b - 1) * h) + A = ↑(b ^ h : Nat) + 1 →
        BridgePlacement b e (b ^ h) (V * b ^ θ * b ^ (h+h)) ((b - 1) * h)
          d0 d Λ U (U * b ^ Λ) W v R n Z l A T := by
  obtain ⟨Λ, W, v, Z, l, hl, hΛ, place⟩ := S.prepare n d large hd T mult same N
  obtain ⟨h₀, Y, U₀, X, _, _, _, B, _⟩ := place 0
  let E := n * W + R
  have hE : E % (b - 1) = (d - d0) % (b - 1) := by
    have hmod := digits_mod B.base (U₀ * b ^ Λ)
    rw [digits_shift B.base, ← B.shift, ← B.height, Nat.add_assoc, Nat.mul_add_mod] at hmod
    rw [show d - d0 = digits b U₀ by have := B.drift; omega]
    exact hmod.symm
  obtain ⟨H0, bound⟩ := affine_pow B.base (b - 1) (E + b ^ Λ)
  refine ⟨Λ, W, v, Z, l, E, hl, hΛ, rfl, hE, H0, ?_⟩
  intro h U V θ hh height hU hs hV hn hv hθ balance
  have room := bound h (Nat.le_of_lt hh)
  rw [← Nat.add_assoc, height] at room
  exact B.replace_prefixes room height hU hs hV hn hv hθ balance

end Classification.General
