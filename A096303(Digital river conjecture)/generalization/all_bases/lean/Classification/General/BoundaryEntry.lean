import Classification.General.FiniteReduction
import Classification.General.Placement

/-!
First entry into a physical square block in EntranceChain §3. A global
digit bound prevents a jump over the preceding block. Its local drift then
gives the sharper estimate for the actual overshoot.
-/

namespace Classification.General

namespace FiniteEntrance

/-- This height threshold depends on the start and fixed placement data
only. It works simultaneously for every block with a preceding block. -/
def entryCutoff (b d0 x : Nat) (A : Int) : Nat :=
  x + (b - 1) * d0 + A.natAbs + 1

/-- The crossing is at step t + 1. Keep the preceding input, the first
arrival, and the signed bound, including the gain from the block index. -/
structure FirstEntry (b e h Y x j : Nat) (A : Int) (t u : Nat) : Prop where
  before : ∀ s : Nat, s ≤ t → term b e x s < blockStart (b ^ h) Y j
  previous : blockStart (b ^ h) Y (j+1) ≤ term b e x t
  hit : term b e x (t+1) = blockStart (b ^ h) Y j + u
  inside : u < b ^ h * b ^ h
  bound : (u : Int) + ↑j + 2 + A ≤ ↑(b ^ h : Nat) + ↑((b - 1) * h)

variable {b e h Y x j t u P : Nat} {A : Int}

theorem FirstEntry.offset_le (E : FirstEntry b e h Y x j A t u) :
    u ≤ b ^ h + (b - 1) * h + A.natAbs + 1 := by
  have hs := E.bound
  have hA : -A ≤ (A.natAbs : Int) := by simpa using (Int.le_natAbs (a := -A))
  omega

theorem FirstEntry.accepted (E : FirstEntry b e h Y x j A t u)
    {accept : Nat → Nat → Prop} (ok : accept j (blockStart (b ^ h) Y j + u)) :
    Accepted b e (b ^ h) Y x accept j := by
  refine ⟨t+1, ?_, ?_, ?_, ?_⟩
  · rw [E.hit]
    exact Nat.le_add_right _ _
  · rw [E.hit]
    exact Nat.add_lt_add_left E.inside _
  · exact fun s hs => E.before s (Nat.le_of_lt_succ hs)
  · rw [E.hit]
    exact ok

/-- An arbitrary acceptance predicate need only be checked at this one
position. Any witness of acceptance uses the same first crossing. -/
theorem FirstEntry.accepted_iff (E : FirstEntry b e h Y x j A t u)
    (accept : Nat → Nat → Prop) :
    Accepted b e (b ^ h) Y x accept j ↔ accept j (blockStart (b ^ h) Y j + u) := by
  refine ⟨?_, fun ok => E.accepted ok⟩
  rintro ⟨s, hlo, _, first, good⟩
  have hs : s = t + 1 := by
    by_cases h : s ≤ t
    · have := E.before s h
      omega
    by_cases h' : t + 1 < s
    · have := first _ h'
      rw [E.hit] at this
      omega
    omega
  rw [hs, E.hit] at good
  exact good

/-- For every checked row there is one spare square before block J. -/
private theorem preceding_checked :
    Obstruction.rows.all (fun r => decide (r.J + 2 ≤ r.b)) = true := by decide +kernel

theorem row_preceding {r : Obstruction.Row} (hr : r ∈ Obstruction.rows) : r.J + 2 ≤ r.b :=
  of_decide_eq_true (List.all_eq_true.mp preceding_checked r hr)

theorem blockStart_preceding (room : (j + 2) * (P * P) ≤ Y) :
    blockStart P Y (j+1) + P * P = blockStart P Y j := by
  unfold blockStart
  rw [Nat.succ_mul (j+1)] at room ⊢
  omega

/- Use the lower bound x + t on the path to obtain a finite upper bound
for the first crossing time of any threshold above x. -/
theorem first_crossing (hb : 2 ≤ b) (hx : Permitted e x) {L : Nat} (hl : x < L) :
    ∃ t : Nat, (∀ s : Nat, s ≤ t → term b e x s < L) ∧ L ≤ term b e x (t+1) := by
  suffices ∀ k : Nat, L ≤ term b e x k →
      ∃ t : Nat, (∀ s : Nat, s ≤ t → term b e x s < L) ∧ L ≤ term b e x (t+1) from
    this L (Nat.le_trans (Nat.le_add_left _ _) (path_growth hb hx L))
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases h : ∃ i, i < k ∧ L ≤ term b e x i
    · obtain ⟨i, hi, hi'⟩ := h
      exact ih i hi hi'
    cases k with
    | zero =>
      rw [term] at hk
      omega
    | succ t =>
      exact ⟨t, fun s hs => Nat.lt_of_not_ge (fun ge => h ⟨s, Nat.lt_succ_of_le hs, ge⟩), hk⟩

end FiniteEntrance

open FiniteEntrance

variable {b e d0 h Y x j : Nat} {A : Int}

/-- The positive padded prefix makes at least b full blocks available. -/
theorem BridgeBoundary.room (B : BridgeBoundary b e d0 h Y A) (hb : 2 ≤ b) :
    b * (b ^ h * b ^ h) ≤ Y := by
  obtain ⟨V, θ, hp, _, _, hθ, hY, _⟩ := B.form
  have hlarge : b ≤ b ^ θ := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ θ from hθ)
  rw [hY, ← Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_trans hlarge (Nat.le_mul_of_pos_left _ hp))

/-- A step starting anywhere below Y is shorter than a full square block. -/
theorem BridgeBoundary.jump_lt_square (B : BridgeBoundary b e d0 h Y A) (hb : 2 ≤ b)
    (hh : (b - 1) * d0 + A.natAbs + 1 < h) {z : Nat} (hz : z < Y) :
    digits b z + e < b ^ h * b ^ h := by
  have hstep := B.jump z hz
  have hmargin := pow_margin hb (by omega : 0 < h)
  have hg := pow_grows hb h
  have hs := Nat.mul_lt_mul_of_pos_right (by omega : 2 < b ^ h) (by omega : 0 < b ^ h)
  rw [Nat.two_mul] at hs
  omega

/-- A path starting below the target block first enters it from its immediate
predecessor. The local digit sum is at most 2H, and the effective drift
in that predecessor is P - H - A - (j+1). -/
theorem BridgeBoundary.first_entry_of_lt (B : BridgeBoundary b e d0 h Y A) (hb : 2 ≤ b)
    (hx : Permitted e x) (hh : (b - 1) * d0 + A.natAbs + 1 < h)
    (hj : j + 2 ≤ b) (below : x < blockStart (b ^ h) Y j) :
    ∃ t u : Nat, FirstEntry b e h Y x j A t u := by
  let P := b ^ h
  let L := blockStart P Y j
  let Q := blockStart P Y (j+1)
  have hblocks := Nat.le_trans (Nat.mul_le_mul_right (P * P) hj) (B.room hb)
  have hQ : Q + P * P = L := blockStart_preceding hblocks
  obtain ⟨t, before, hnext⟩ := first_crossing hb hx below
  let z := term b e x t
  have hz : z < L := before _ (Nat.le_refl _)
  have hzy : z < Y := Nat.lt_of_lt_of_le hz (Nat.sub_le _ _)
  have hjump : digits b z + e < P * P := B.jump_lt_square hb hh hzy
  have hcross : L ≤ step b e z := hnext
  have hprev : Q ≤ z := by unfold step at hcross; omega
  let q := z - Q
  have hq : q < P * P := by unfold q; omega
  have hlow : q < b ^ (h+h) := by rw [Nat.pow_add]; exact hq
  have hd := digits_power_bound hb hlow
  rw [Nat.mul_add] at hd
  obtain ⟨c, hc, localStep⟩ := B.drifts (j+1) (by omega)
  have hs : step b e z = Q + step b c q := by
    have hs' := localStep q hlow
    rw [Nat.pow_add] at hs'
    change step b e (Q + q) = Q + step b c q at hs'
    rw [show Q + q = z from Nat.add_sub_of_le hprev] at hs'
    exact hs'
  let u := step b e z - L
  have hit : step b e z = L + u := (Nat.add_sub_of_le hcross).symm
  refine ⟨t, u, before, hprev, hit, ?_, ?_⟩
  · change u < P * P
    unfold step at hit
    omega
  · change (u : Int) + ↑j + 2 + A ≤ ↑P + ↑((b - 1) * h)
    change (c : Int) = ↑P - ↑((b - 1) * h) - A - ↑(j + 1) at hc
    rw [step] at hs hit
    unfold step at hs
    omega

/-- A single explicit cutoff, independent of the boundary Y, works for
all blocks j with j + 2 ≤ b. -/
theorem BridgeBoundary.first_entry (B : BridgeBoundary b e d0 h Y A) (hb : 2 ≤ b)
    (hx : Permitted e x) (hh : entryCutoff b d0 x A < h) (hj : j + 2 ≤ b) :
    ∃ t u : Nat, FirstEntry b e h Y x j A t u := by
  unfold entryCutoff at hh
  have hp := pow_grows hb h
  have hs := Nat.le_mul_of_pos_right (b ^ h) (by omega : 0 < b ^ h)
  have hblocks := Nat.le_trans (Nat.mul_le_mul_right (b ^ h * b ^ h) hj) (B.room hb)
  have hprev := blockStart_preceding hblocks
  exact B.first_entry_of_lt hb hx (by omega) hj (by omega)

/-- At entry the shifted phase in local coordinates is the physical phase
after exactly t + 1 steps. The local drift c is for the newly entered block. -/
theorem BridgeBoundary.entry_phase (B : BridgeBoundary b e d0 h Y A) (hb : 2 ≤ b)
    (hj : j < b) {t u : Nat} (E : FirstEntry b e h Y x j A t u) :
    ∃ c : Nat, (c : Int) = ↑(b ^ h : Nat) - ↑((b - 1) * h) - A - ↑j ∧
      (u + c) % (b - 1) = (2 ^ (t+1) * (x + e)) % (b - 1) := by
  obtain ⟨c, hc, move⟩ := B.drifts j hj
  have h0 := move 0 (Nat.pow_pos (by omega))
  rw [Nat.pow_add] at h0
  let L := blockStart (b ^ h) Y j
  change step b e (L + 0) = L + step b c 0 at h0
  simp only [Nat.add_zero, step, digits_zero, Nat.zero_add] at h0
  have hd : digits b L + e = c := by omega
  have hm : (L + e) % (b - 1) = c % (b - 1) := by
    rw [← Nat.mod_add_mod, ← digits_mod hb L, Nat.mod_add_mod, hd]
  refine ⟨c, hc, ?_⟩
  rw [← shifted hb, E.hit, Nat.add_right_comm, ← Nat.mod_add_mod (L + e),
      hm, Nat.mod_add_mod, Nat.add_comm c]

/-- A single cutoff for the entire row, chosen before the boundary. -/
theorem FiniteEntrance.row_entries {r : Obstruction.Row} (hr : r ∈ Obstruction.rows)
    (d0 : Nat) (A : Int) (hx : Permitted e x) :
    ∃ H0 : Nat, ∀ h : Nat, H0 < h → ∀ Y : Nat, BridgeBoundary r.b e d0 h Y A →
      ∀ j : Nat, j ≤ r.J → ∃ t u : Nat, FirstEntry r.b e h Y x j A t u ∧
        u ≤ r.b ^ h + (r.b - 1) * h + A.natAbs + 1 := by
  refine ⟨entryCutoff r.b d0 x A, ?_⟩
  intro h hh Y B j hj
  have hJ := row_preceding hr
  obtain ⟨t, u, E⟩ := B.first_entry (by omega) hx hh (by omega : j + 2 ≤ r.b)
  exact ⟨t, u, E, E.offset_le⟩

end Classification.General
