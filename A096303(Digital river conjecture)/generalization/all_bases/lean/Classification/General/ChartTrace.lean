import Classification.General.Chart
import Classification.General.BoundaryEntry

/-! Reading a signed chart on the actual orbit. A hold of the signed
clock implies a physical hold. The converse has one additional case,
when a negative depth returns to the nonnegative side. -/
namespace Classification.General

open FiniteEntrance

namespace Chart

def LocalRule (b e P d B : Nat) : Prop :=
  ∀ u : Nat, u < P*P → step b e (B+u) = B + step b d u

/-- A finite portion of the path starting at physical time `u` in the
block with origin `B`. The output after the final step may leave it. -/
structure Trace (b e P H B x u n : Nat) (A : Int) (s : State) : Prop where
  valid : ∀ i, i < n → Valid P (run b P H A s i)
  actual : ∀ i, i ≤ n → term b e x (u+i) = B + position P (run b P H A s i)

/-- Physical times corresponding to signed holds on the indicated segment. -/
def Marked (b P H u n : Nat) (A : Int) (s : State) (time : Nat) : Prop :=
  ∃ i < n, time = u+i ∧ Holds b P H A (run b P H A s i)

variable {b e P h H d B Y j x u n i : Nat} {A : Int} {s : State}
    (S : Chart b h P H d A)

include S

/-- Reading the shifted residue requires no information about the
prefix beyond the effective local drift at offset zero. -/
theorem physical_phase (rule : LocalRule b e P d B) (hu : s.depth < (P : Int)) :
    phase A s % ↑(b-1) = (-↑(B + position P s + e) : Int) % ↑(b-1) := by
  have hb := S.base
  have hp : 0 < P := by rw [S.width]; exact Nat.pow_pos (by omega)
  have h0 := rule 0 (Nat.mul_pos hp hp)
  simp only [step, Nat.add_zero, digits_zero, Nat.zero_add] at h0
  have hd : ((b-1 : Nat) : Int) ∣ (B : Int)-digits b B := by
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.ofNat_emod,
        ← Int.ofNat_emod, digits_mod (by omega : 2 ≤ b)]
  rw [S.local_phase hu]
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [show (-↑(position P s+d) : Int) - -↑(B+position P s+e) = (B : Int)-digits b B by omega]
  exact Int.emod_eq_zero_of_dvd hd

/-- The initial normalized label is the negative shifted residue after
all physical iterations preceding this entrance. -/
theorem normal_entry (rule : LocalRule b e P d B) {v : Nat}
    (here : term b e x u = B+v) :
    Normal b A (enter P v) (-↑(2^u*(x+e) : Nat)) := by
  have hb := S.base
  have hu : (enter P v).depth < (P : Int) := by simp only [enter]; omega
  unfold Normal
  rw [S.physical_phase rule hu, position_enter, ← here, show (enter P v).clock = 0 from rfl,
      Int.pow_zero, Int.one_mul, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [show (-↑(term b e x u+e) : Int) - -↑(2^u*(x+e) : Nat) =
        ↑(2^u*(x+e) : Nat) - ↑(term b e x u+e) by omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.ofNat_emod, ← Int.ofNat_emod,
      shifted (by omega : 2 ≤ b)]

/-- It is enough to bound the negative depths along the run. The upper
bound follows from the reset formula, and the clock bound follows from
the physical input remaining inside the square. -/
theorem trace_of_bounds (rule : LocalRule b e P d B)
    (start : term b e x u = B + position P s) (upper : s.depth < P)
    (inside : ∀ i, i < n → term b e x (u+i) < B+P*P)
    (lower : ∀ i, i < n → -(P : Int) ≤ (run b P H A s i).depth) :
    Trace b e P H B x u n A s := by
  have actual (i : Nat) (hi : i ≤ n) :
      term b e x (u+i) = B + position P (run b P H A s i) := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have prev := ih (by omega)
      have h := inside i hi
      rw [prev] at h
      rw [Nat.add_succ, term, prev, rule _ (by omega), run,
          S.step_position (lower i hi) (S.run_upper upper i)]
  refine ⟨?_, actual⟩
  intro i hi
  have h := inside i hi
  rw [actual i (Nat.le_of_lt hi)] at h
  exact Valid.of_position (lower i hi) (S.run_upper upper i) (by omega)

/-- Detect the two possible kinds of physical hold. Signed clock holds
are precisely the physical holds whose input depth is nonnegative. -/
theorem holdAt_iff (hs : Valid P s)
    (here : term b e x u = blockStart P Y j + position P s)
    (after : term b e x (u+1) = blockStart P Y j + step b d (position P s)) :
    HoldAt b e P Y x j u ↔ Holds b P H A s ∨
      (s.depth < 0 ∧ 0 ≤ (advance b P H A s).depth) := by
  obtain ⟨lo, hi⟩ := cell_bounds hs.lower hs.upper
  have criterion : HoldAt b e P Y x j u ↔ step b d (position P s) < (cell s+1)*P := by
    constructor
    · rintro ⟨k, _, hlo, hhi⟩
      have hk : k ≤ cell s := by
        by_cases h : k ≤ cell s
        · exact h
        have := Nat.mul_le_mul_right P (by omega : cell s+1 ≤ k)
        omega
      have := Nat.mul_le_mul_right P (by omega : k+1 ≤ cell s+1)
      omega
    · intro h
      exact ⟨cell s, hs.inside, by omega, by omega⟩
  rw [criterion]
  have he := S.step_raw hs.lower hs.upper
  rw [Nat.succ_mul (s.clock+1)] at he
  by_cases hp : 0 ≤ s.depth
  · rw [cell, if_pos hp]
    unfold Holds
    omega
  have hn := S.no_negative_hold (by omega : s.depth < 0)
  rw [cell, if_neg hp, Nat.succ_mul (s.clock+1), ordinary hn]
  dsimp only
  unfold Holds at hn ⊢
  omega

theorem holdAt_of_hold (rule : LocalRule b e P d (blockStart P Y j)) (hs : Valid P s)
    (here : term b e x u = blockStart P Y j + position P s)
    (hh : Holds b P H A s) : HoldAt b e P Y x j u := by
  have after : term b e x (u+1) = blockStart P Y j + step b d (position P s) := by
    rw [term, here, rule _ hs.in_block]
  exact (S.holdAt_iff hs here after).mpr (.inl hh)

theorem trace_hold_iff (trace : Trace b e P H (blockStart P Y j) x u n A s) (hi : i < n) :
    HoldAt b e P Y x j (u+i) ↔ Holds b P H A (run b P H A s i) ∨
      ((run b P H A s i).depth < 0 ∧ 0 ≤ (run b P H A s (i+1)).depth) := by
  have hs := trace.valid i hi
  have after := trace.actual (i+1) hi
  rw [Nat.add_succ, run, ← S.step_position hs.lower hs.upper] at after
  exact S.holdAt_iff hs (trace.actual i (Nat.le_of_lt hi)) after

theorem marked_hold (trace : Trace b e P H (blockStart P Y j) x u n A s)
    {time : Nat} (mark : Marked b P H u n A s time) : HoldAt b e P Y x j time := by
  obtain ⟨i, hi, rfl, hh⟩ := mark
  exact (S.trace_hold_iff trace hi).mpr (.inl hh)

theorem marked_iff (trace : Trace b e P H (blockStart P Y j) x u n A s) (hi : i < n) :
    Marked b P H u n A s (u+i) ↔
      HoldAt b e P Y x j (u+i) ∧ 0 ≤ (run b P H A s i).depth := by
  constructor
  · intro mark
    refine ⟨S.marked_hold trace mark, ?_⟩
    obtain ⟨k, _, he, hh⟩ := mark
    rw [show i = k by omega]
    exact Int.le_of_not_gt (fun h => S.no_negative_hold h hh)
  · rintro ⟨ha, hp⟩
    refine ⟨i, hi, rfl, ?_⟩
    rcases (S.trace_hold_iff trace hi).mp ha with h | ⟨h, _⟩
    · exact h
    omega

omit S

/-- Clock P and clock zero give the same point on adjacent physical
blocks. The normalized label is described by `Chart.normal_cross`. -/
theorem adjacent (room : (j+2)*(P*P) ≤ Y) (upper : s.depth < (P : Int))
    (clock : s.clock = P) :
    blockStart P Y (j+1) + position P s =
      blockStart P Y j + position P ⟨0, s.depth⟩ := by
  rw [position_cross upper clock]
  unfold blockStart
  rw [Nat.succ_mul (j+1)] at room ⊢
  omega

/-- Identify the exact lead and overshoot used to address the merged
list in the last block. -/
theorem terminal_position {τ w t : Nat} (room : P*P ≤ Y) (clock : t+1+τ = P) (hw : w < P) :
    blockStart P Y 0 + position P ⟨t, ↑w⟩ = Y - τ*P - 1 - w := by
  have h : (t+1)*P + τ*P = P*P := by rw [← Nat.add_mul, clock]
  rw [Nat.succ_mul] at h
  have upper : (⟨t, ↑w⟩ : State).depth < (P : Int) := by dsimp only; omega
  rw [position_positive upper (Int.ofNat_nonneg _)]
  simp only [blockStart, Nat.zero_add, Nat.one_mul, Int.toNat_ofNat, Nat.succ_mul]
  omega

end Chart

/-- Every earlier block supplied by a bridge boundary carries the
required signed chart, with the block index added to the coefficient. -/
theorem BridgeBoundary.chart {b e d0 h Y j : Nat} {A : Int}
    (edge : BridgeBoundary b e d0 h Y A) (hb : 3 ≤ b) (hj : j < b) :
    ∃ d : Nat, Chart b h (b^h) ((b-1)*h) d (A+j) ∧
      Chart.LocalRule b e (b^h) d (blockStart (b^h) Y j) := by
  obtain ⟨d, hd, rule⟩ := edge.drifts j hj
  rw [Nat.pow_add] at rule
  exact ⟨d, ⟨hb, rfl, rfl, by omega⟩, rule⟩

/-- Trace the physical orbit from first entry in block j+1 through first
entry in block j. The only extra dynamical bound is on the negative
depths at inputs. No restriction on the sign of the output is needed. -/
theorem BridgeBoundary.trace_between_entries {b e d0 h Y j x t u t' u' : Nat} {A : Int}
    (edge : BridgeBoundary b e d0 h Y A) (hb : 3 ≤ b) (hj : j+2 ≤ b)
    (E : FirstEntry b e h Y x (j+1) A t u) (F : FirstEntry b e h Y x j A t' u')
    (lower : ∀ i, i < t'-t → -(↑(b^h : Nat) : Int) ≤
      (Chart.run b (b^h) ((b-1)*h) (A+↑(j+1)) (Chart.enter (b^h) u) i).depth) :
    t < t' ∧
    Chart.Trace b e (b^h) ((b-1)*h) (blockStart (b^h) Y (j+1)) x (t+1) (t'-t)
      (A+↑(j+1)) (Chart.enter (b^h) u) ∧
    Chart.position (b^h)
      (Chart.run b (b^h) ((b-1)*h) (A+↑(j+1)) (Chart.enter (b^h) u) (t'-t)) = b^h*b^h+u' := by
  obtain ⟨d, S, rule⟩ := edge.chart hb (by omega : j+1 < b)
  have room := Nat.le_trans (Nat.mul_le_mul_right (b^h*b^h) hj) (edge.room (by omega))
  have adjacent := blockStart_preceding room
  have earlier : t < t' := by
    by_cases he : t' < t
    · have h := E.before (t'+1) he
      rw [F.hit, ← adjacent] at h
      omega
    by_cases heq : t = t'
    · have h := E.hit
      rw [heq, F.hit, ← adjacent] at h
      have := E.inside
      omega
    omega
  have trace : Chart.Trace b e (b^h) ((b-1)*h) (blockStart (b^h) Y (j+1)) x (t+1) (t'-t)
      (A+↑(j+1)) (Chart.enter (b^h) u) := by
    apply S.trace_of_bounds rule _ _ _ lower
    · rw [Chart.position_enter, E.hit]
    · simp only [Chart.enter]
      omega
    · intro i hi
      rw [adjacent]
      exact F.before _ (by omega)
  have last := trace.actual (t'-t) (Nat.le_refl _)
  rw [show t+1+(t'-t) = t'+1 by omega, F.hit, ← adjacent, Nat.add_assoc] at last
  exact ⟨earlier, trace, Nat.add_left_cancel last.symm⟩

namespace FiniteEntrance

variable {b e h Y x j t u n i d0 : Nat} {A : Int}

/-- A block mark is a signed hold on a trace from the first entry.
Starting all traces at that same entry rules out alternative signed
representations of the current physical point. -/
def BlockMark (b e h Y x : Nat) (A : Int) (j time : Nat) : Prop :=
  j < b ∧ ∃ t u n : Nat, FirstEntry b e h Y x j A t u ∧
    Chart.Trace b e (b^h) ((b-1)*h) (blockStart (b^h) Y j) x (t+1) n
      (A+j) (Chart.enter (b^h) u) ∧
    Chart.Marked b (b^h) ((b-1)*h) (t+1) n (A+j) (Chart.enter (b^h) u) time

theorem FirstEntry.unique (E : FirstEntry b e h Y x j A t u)
    {t' u' : Nat} (F : FirstEntry b e h Y x j A t' u') : t = t' ∧ u = u' := by
  have ht : t = t' := by
    by_cases hl : t < t'
    · have h := F.before (t+1) hl
      rw [E.hit] at h
      omega
    by_cases hr : t' < t
    · have h := E.before (t'+1) hr
      rw [F.hit] at h
      omega
    omega
  subst t'
  exact ⟨rfl, Nat.add_left_cancel (E.hit.symm.trans F.hit)⟩

/-- This is the raw physical implication used in the obstruction test. -/
theorem blockMark_raw (edge : BridgeBoundary b e d0 h Y A) (hb : 3 ≤ b) :
    ∀ j time, BlockMark b e h Y x A j time → HoldAt b e (b^h) Y x j time := by
  rintro j time ⟨hj, t, u, n, _, tr, mark⟩
  obtain ⟨_, S, _⟩ := edge.chart hb hj
  exact S.marked_hold tr mark

theorem FirstEntry.mark_iff (E : FirstEntry b e h Y x j A t u) (hj : j < b)
    (tr : Chart.Trace b e (b^h) ((b-1)*h) (blockStart (b^h) Y j) x (t+1) n
      (A+j) (Chart.enter (b^h) u)) (hi : i < n) :
    BlockMark b e h Y x A j (t+1+i) ↔
      Chart.Holds b (b^h) ((b-1)*h) (A+j)
        (Chart.run b (b^h) ((b-1)*h) (A+j) (Chart.enter (b^h) u) i) := by
  constructor
  · rintro ⟨_, t', u', _, F, _, k, _, he, hh⟩
    obtain ⟨rfl, rfl⟩ := E.unique F
    rw [show i = k by omega]
    exact hh
  · exact fun hh => ⟨hj, t, u, n, E, tr, i, hi, rfl, hh⟩

theorem FirstEntry.after_last (E : FirstEntry b e h Y x j A t u) (hj : j < b)
    (tr : Chart.Trace b e (b^h) ((b-1)*h) (blockStart (b^h) Y j) x (t+1) n
      (A+j) (Chart.enter (b^h) u))
    (last : LastMarked (BlockMark b e h Y x A) j (t+1+i)) :
    ∀ k, i+1 ≤ k → k < n → ¬ Chart.Holds b (b^h) ((b-1)*h) (A+j)
      (Chart.run b (b^h) ((b-1)*h) (A+j) (Chart.enter (b^h) u) k) := by
  intro k hk hk' hh
  have := last.2 _ ((E.mark_iff hj tr hk').mpr hh)
  omega

end FiniteEntrance

end Classification.General
