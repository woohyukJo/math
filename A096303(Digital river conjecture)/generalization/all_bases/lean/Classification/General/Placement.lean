import Classification.General.HeightChoice
import Classification.General.Realization
import Classification.General.Layout

/-!
The second interpolation and the external placement of FiniteBridge §5.
The two auxiliary constants are chosen before the decreasing construction.
After that construction the digit fields can be fixed independently of the
final height, which remains arbitrarily large in the specified progression.
-/

namespace Classification.General

variable {b e n m h0 d0 R d : Nat} {A : Int}

/-- The choices made before selecting the translations or the inner drift.
The final field F will be n * W, a multiple of a sufficiently high radix power. -/
structure PlacementSeed (b e m h0 d0 R : Nat) (A : Int) : Prop where
  base : 3 ≤ b
  after : e < d0
  cost : 0 ≤ (d0 : Int) + A
  initial : 0 ≤ (R : Int) + A
  residue : (R + d0) % (b - 1) = 1 % (b - 1)
  padding : ((d0 : Int) + A) % ↑(b - 1 : Nat) = 2 % ↑(b - 1 : Nat)
  choose : ∃ E0 : Nat, ∀ Λ F r : Nat, E0 ≤ Λ → b ^ E0 ∣ F → m + 1 ≤ r →
    (F + R) % (b - 1) = r % (b - 1) → ∀ t : Nat,
      ∃ h U : Nat, t < h ∧ h % m = h0 % m ∧ U % b = 1 ∧ digits b U = r ∧
        (b - 1) * h + F + R = U * b ^ Λ

/-- Choose d0 and R with their required signed congruences and enough
freedom to realize the height progression later. -/
theorem placement_seed (hb : 3 ≤ b) (e m h0 : Nat) (hm : 0 < m) (A : Int) :
    ∃ d0 R : Nat, PlacementSeed b e m h0 d0 R A := by
  let D := b - 1
  have hD : 0 < D := by unfold D; omega
  let s := e + A.toNat + 1
  let d0 := ((2 : Int) + ↑(D * s) - A).toNat
  have hs := Nat.le_mul_of_pos_left s hD
  have hd : e < d0 := by unfold d0; unfold s at *; omega
  have heq : (d0 : Int) + A = 2 + ↑(D * s) := by unfold d0; unfold s at *; omega
  have hpad : ((d0 : Int) + A) % ↑D = 2 % ↑D := by
    rw [heq, Int.ofNat_mul, Int.add_mul_emod_self_left]
  obtain ⟨L, E0, _, hL, lift⟩ := choose_height (b := b) (by omega) hm h0
  let R0 := D * d0 + 1 - d0
  have hr0 : R0 + d0 = D * d0 + 1 := by
    have := Nat.le_mul_of_pos_left d0 hD
    unfold R0
    omega
  obtain ⟨R, hr, hdiv, hmod⟩ :=
    choose_height_offset (by omega : 2 ≤ b) hL h0 R0 (-A).toNat
  refine ⟨d0, R, hb, hd, by omega, by omega, ?_, hpad, E0, ?_⟩
  · change (R + d0) % D = 1 % D
    rw [← Nat.mod_add_mod, hmod, Nat.mod_add_mod, hr0, Nat.mul_add_mod]
  · intro Λ F r hΛ hF hlarge hc t
    have hdiv' : L ∣ D * h0 + (F + R) := by
      rw [Nat.add_left_comm]
      exact Nat.dvd_add (Nat.dvd_trans hL hF) hdiv
    obtain ⟨h, U, hh, hm', hu, hs', hx⟩ := lift Λ (F + R) r hΛ hlarge hdiv' hc t
    exact ⟨h, U, hh, hm', hu, hs', by rw [Nat.add_assoc, hx]⟩

theorem PlacementSeed.residue_int (S : PlacementSeed b e m h0 d0 R A) :
    ((R : Int) % ↑(b - 1 : Nat) + (d0 : Int) % ↑(b - 1 : Nat)) % ↑(b - 1 : Nat) =
      (1 : Int) % ↑(b - 1 : Nat) := by
  rw [← Int.add_emod, ← Int.ofNat_add, ← Int.ofNat_emod, S.residue, Int.ofNat_emod]
  rfl

/- Cancelling the common d0 in the height congruence. -/
private theorem PlacementSeed.compatible (S : PlacementSeed b e m h0 d0 R A)
    (large : d0 + m + 1 ≤ d) (hd : d % (b - 1) = 1)
    {F : Nat} (hF : b - 1 ∣ F) :
    (F + R) % (b - 1) = (d - d0) % (b - 1) := by
  let D := b - 1
  have hD : 1 < D := by unfold D; have := S.base; omega
  have undo (x : Nat) : ((x + d0) % D + (D * d0 - d0)) % D = x % D := by
    rw [Nat.mod_add_mod, Nat.add_assoc,
        Nat.add_sub_of_le (Nat.le_mul_of_pos_left d0 (by omega : 0 < D)),
        Nat.add_mul_mod_self_left]
  have hr : (F + R + d0) % D = (d - d0 + d0) % D := by
    rw [Nat.sub_add_cancel (by omega : d0 ≤ d), Nat.add_assoc, Nat.add_mod,
        Nat.mod_eq_zero_of_dvd hF, Nat.zero_add, Nat.mod_mod, S.residue, hd,
        Nat.mod_eq_of_lt hD]
  rw [← undo (F + R), hr, undo]

/- Choose the baseline at least d. Then W ≤ (b-1)*Λ, so a single affine
bound at Λ leaves room for every decreasing row and its low field. -/
private theorem placement_fields (hb : 3 ≤ b) (n : Nat) (hd : d % (b - 1) = 1)
    (T : Nat → Int)
    (mult : ∀ i, 0 < i → i ≤ n → ((b - 1 : Nat) : Int) ∣ T i)
    (same : ∀ i, 0 < i → b * i ≤ n → T (b * i) = T i) (N E0 : Nat) :
    ∃ Λ W v Z l : Nat, N < l ∧ N < Λ ∧ E0 ≤ Λ ∧ b ^ E0 ∣ W ∧ b - 1 ∣ W ∧
      W = Z * b ^ l ∧ d + (b - 1) * Λ = W + v + 1 ∧ n * W + b ^ l < b ^ Λ ∧
      ∀ i, 0 < i → i ≤ n → (digits b (i * Z) : Int) = ↑v + T i := by
  have hb2 : 2 ≤ b := by omega
  let D := b - 1
  have hD : 0 < D := by unfold D; omega
  obtain ⟨v0, interp⟩ := interpolate hb2 n T mult same
  let v := D * (v0 + d)
  have hv : v0 + d ≤ v := Nat.le_mul_of_pos_left _ hD
  have hvd : D ∣ v := Nat.dvd_mul_right _ _
  obtain ⟨Z, hp, hZ, hs⟩ := interp v (by omega) hvd
  obtain ⟨q, bound⟩ := affine_pow hb2 ((n + 1) * D) 0
  let l := N + E0 + 1 + D * (N + 1 + E0 + q)
  let W := Z * b ^ l
  have hw : b ^ l ≤ W := Nat.le_mul_of_pos_left _ hp
  have hwd : D ∣ W := Nat.dvd_mul_right_of_dvd hZ _
  have hd1 : D ∣ d - 1 := by
    have ht := Nat.mod_add_div d D
    rw [hd] at ht
    exact ⟨d / D, by omega⟩
  have hdiv : D ∣ W + v + 1 - d := by
    have ht := Nat.mod_add_div d D
    rw [hd] at ht
    rw [show W + v + 1 - d = W + (v - (d - 1)) by omega]
    exact Nat.dvd_add hwd (Nat.dvd_sub hvd hd1)
  obtain ⟨Λ, hΛ⟩ := hdiv
  have hbal : d + D * Λ = W + v + 1 := by omega
  have hwΛ : W ≤ D * Λ := by omega
  have hlarge : N + 1 + E0 + q ≤ Λ := by
    have ht := pow_grows hb2 l
    apply Nat.le_of_mul_le_mul_left _ hD
    unfold l at ht
    unfold l at hw
    omega
  refine ⟨Λ, W, v, Z, l, by unfold l; omega, by omega, by omega, ?_, hwd, rfl, hbal, ?_, hs⟩
  · exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow b (by unfold l; omega : E0 ≤ l)) Z
  · have ht := bound Λ (by omega)
    rw [Nat.mul_assoc, Nat.add_zero] at ht
    have hmul := Nat.mul_le_mul_left (n + 1) hwΛ
    rw [Nat.succ_mul] at hmul
    omega

/-- Keep the prefix and the earlier square blocks available to the entrance
argument after using the final block to realize the bridge. -/
structure BridgeBoundary (b e d0 h Y : Nat) (A : Int) : Prop where
  form : ∃ V θ : Nat, 0 < V ∧ ¬ b ∣ V ∧ e + digits b V = d0 ∧ 0 < θ ∧
    Y = V * b ^ θ * b ^ (h+h) ∧
    (d0 : Int) + ↑((b - 1) * θ) + ↑((b - 1) * h) + A = ↑(b ^ h : Nat) + 1
  chain : ∀ j : Nat, j < b → LeftBlock b e (b ^ h) (Y - j * b ^ (h+h))
    ((b - 1) * h) (A + j)
  drifts : ∀ j : Nat, j < b →
    ∃ c : Nat, (c : Int) = ↑(b ^ h : Nat) - ↑((b - 1) * h) - A - ↑j ∧
      ∀ x : Nat, x < b ^ (h+h) →
        step b e (Y - (j+1) * b ^ (h+h) + x) =
          Y - (j+1) * b ^ (h+h) + step b c x
  jump : ∀ x : Nat, x < Y →
    digits b x + e ≤ b ^ h + (b - 1) * h + (b - 1) * d0 + A.natAbs + 1

/-- With a fixed outer drift, every sufficiently large height admits
a boundary with the entire chain and the bound on preceding jumps. -/
theorem BridgeBoundary.choose (hb : 2 ≤ b) (hd : e < d0)
    (ok : ((d0 : Int)+A)%↑(b-1 : Nat) = (2 : Int)%↑(b-1 : Nat))
    (h : Nat) (large : d0 + A.toNat < h) :
    ∃ Y, b*b^(h+h) ≤ Y ∧ BridgeBoundary b e d0 h Y A ∧
      LeftBlock b e (b^h) Y ((b-1)*h) A ∧
      ∀ z : Nat, z < b^h → step b e (Y+z) = Y+step b d0 z := by
  obtain ⟨V, hV, hn, hv, hsmall⟩ := choose_block_prefix_small hb hd
  obtain ⟨θ, hθ, hpad⟩ := choose_block_padding hb ok h large
  let Y := V * b ^ θ * b ^ (h+h)
  have hY : b * b ^ (h+h) ≤ Y := by
    have hle : b ≤ b ^ θ := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ θ from hθ)
    exact Nat.mul_le_mul_right _ (Nat.le_trans hle (Nat.le_mul_of_pos_left _ hV))
  have right (z : Nat) (hz : z < b ^ h) : step b e (Y + z) = Y + step b d0 z := by
    have hle : b ^ h ≤ b ^ (h+h+θ) := Nat.pow_le_pow_right (by omega) (by omega)
    exact right_block_step hb hv (Nat.lt_of_lt_of_le hz hle)
  refine ⟨Y, hY, ?_, left_block hb hV hn hv hθ hpad, right⟩
  · refine ⟨⟨V, θ, hV, hn, hv, hθ, rfl, hpad⟩,
      fun _ hj => left_block_at hb hV hn hv hθ hpad hj,
      fun _ hj => square_block_step hb hV hn hv hθ hpad hj, ?_⟩
    intro x hxy
    have hsize : Y < b ^ (d0 + θ + (h+h)) := by
      rw [Nat.pow_add b (d0 + θ), Nat.pow_add b d0]
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right hsmall (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    have hcap := digits_power_bound hb (Nat.lt_trans hxy hsize)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hcap
    have hA : -A ≤ (A.natAbs : Int) := by simpa using (Int.le_natAbs (a := -A))
    omega

/-- Fix the second multiplier and all field lengths before requesting the
final height. The same lengths work for arbitrarily large height cutoffs. -/
theorem PlacementSeed.prepare (S : PlacementSeed b e m h0 d0 R A) (n d : Nat)
    (large : d0 + m + 1 ≤ d) (hd : d % (b - 1) = 1) (T : Nat → Int)
    (mult : ∀ i, 0 < i → i ≤ n → ((b - 1 : Nat) : Int) ∣ T i)
    (same : ∀ i, 0 < i → b * i ≤ n → T (b * i) = T i) (N : Nat) :
    ∃ Λ W v Z l : Nat, N < l ∧ N < Λ ∧ ∀ H0 : Nat,
      ∃ h Y U X : Nat, H0 < h ∧ h % m = h0 % m ∧ b * b ^ (h+h) ≤ Y ∧
        BridgePlacement b e (b ^ h) Y ((b - 1) * h) d0 d Λ U X W v R n Z l A T ∧
        BridgeBoundary b e d0 h Y A := by
  have hb : 2 ≤ b := Nat.le_trans (by decide : 2 ≤ 3) S.base
  obtain ⟨E0, choose⟩ := S.choose
  obtain ⟨Λ, W, v, Z, l, hl, hΛ, hE, hrad, hdiv, hW, hbal, hgap, hs⟩ :=
    placement_fields S.base n hd T mult same N E0
  have hc := S.compatible large hd (Nat.dvd_mul_left_of_dvd hdiv n)
  obtain ⟨t, bound⟩ := affine_pow hb (b - 1) (n * W + R + b ^ Λ)
  refine ⟨Λ, W, v, Z, l, hl, hΛ, ?_⟩
  intro H0
  obtain ⟨h, U, hh, hm, hu, hsum, hx⟩ := choose Λ (n * W) (d - d0) hE
    (Nat.dvd_mul_left_of_dvd hrad n) (by omega) hc (H0 + d0 + A.toNat + t)
  have hU : 0 < U := by
    by_cases hz : U = 0
    · rw [hz, Nat.zero_mod] at hu
      omega
    · omega
  have hunit : ¬ b ∣ U := by rw [Nat.dvd_iff_mod_eq_zero, hu]; omega
  have hdrift : digits b U + d0 = d := by omega
  have hroom : U * b ^ Λ + b ^ Λ < b ^ h := by
    have := bound h (by omega)
    omega
  obtain ⟨Y,hY,boundary,left,right⟩ := BridgeBoundary.choose hb S.after S.padding h (by omega)
  exact ⟨h,Y,U,U*b^Λ,by omega,hm,hY,
    ⟨hb,left,right,rfl,hU,hunit,hdrift,hx,hbal,hW,hroom,hgap,hs⟩,boundary⟩

/-- External placement with one common cutoff for height and both field
lengths. Use `placement_seed` and `PlacementSeed.prepare` separately to keep
the explicit prefix and the entire chain of preceding blocks. -/
theorem bridge_placement (hb : 3 ≤ b) (e n m h0 : Nat) (hm : 0 < m) (A : Int) :
    ∃ d0 R : Nat, e < d0 ∧ 0 ≤ (d0 : Int) + A ∧ 0 ≤ (R : Int) + A ∧
      ((R : Int) % ↑(b - 1 : Nat) + (d0 : Int) % ↑(b - 1 : Nat)) % ↑(b - 1 : Nat) =
        (1 : Int) % ↑(b - 1 : Nat) ∧
      ((d0 : Int) + A) % ↑(b - 1 : Nat) = (2 : Int) % ↑(b - 1 : Nat) ∧
      ∀ d : Nat, d0 + m + 1 ≤ d → d % (b - 1) = 1 → ∀ T : Nat → Int,
        (∀ i, 0 < i → i ≤ n → ((b - 1 : Nat) : Int) ∣ T i) →
        (∀ i, 0 < i → b * i ≤ n → T (b * i) = T i) →
        ∀ N : Nat, ∃ h Y Λ U X W v Z l : Nat, N < h ∧ h % m = h0 % m ∧
          N < l ∧ N < Λ ∧ b * b ^ (h+h) ≤ Y ∧
          BridgePlacement b e (b ^ h) Y ((b - 1) * h) d0 d Λ U X W v R n Z l A T := by
  obtain ⟨d0, R, S⟩ := placement_seed hb e m h0 hm A
  refine ⟨d0, R, S.after, S.cost, S.initial, S.residue_int, S.padding, ?_⟩
  intro d large hd T mult same N
  obtain ⟨Λ, W, v, Z, l, hl, hΛ, place⟩ := S.prepare n d large hd T mult same N
  obtain ⟨h, Y, U, X, hh, hm', hY, B, _⟩ := place N
  exact ⟨h, Y, Λ, U, X, W, v, Z, l, hh, hm', hl, hΛ, hY, B⟩

end Classification.General
