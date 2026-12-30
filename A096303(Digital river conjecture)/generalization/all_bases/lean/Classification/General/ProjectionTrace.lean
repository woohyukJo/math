import Classification.General.Projection
import Classification.General.HoldGroups

/-! From a signed hold in the terminal block to an exact first passage
and back to the physical point used by EarlyHit. A negative input before
the last nonnegative portion is allowed, as is any earlier signed hold. -/
namespace Classification.General

open FiniteEntrance

namespace Chart

variable {b h P H d e O Y x u n i l : Nat} {s : State} {A : Int}

/-- An input of the last portion either has a bounded initial depth,
or follows a hold or a negative input that forced a fresh start. -/
def Fresh (b P H E : Nat) (A : Int) (s : State) (i : Nat) : Prop :=
  s.depth ≤ E ∨ ∃ j < i, Holds b P H A (run b P H A s j) ∨ (run b P H A s j).depth < 0

/-- The final stretch of nonnegative inputs leading to an actual hold.
Only inputs strictly before its final one are ordinary. -/
structure PositiveTail (b P H : Nat) (A : Int) (s : State) (l i : Nat) : Prop where
  le : l ≤ i
  above : ∀ j, l ≤ j → j ≤ i → 0 ≤ (run b P H A s j).depth
  plain : ∀ j, l ≤ j → j < i → ¬ Holds b P H A (run b P H A s j)
  start : l = 0 ∨ (run b P H A s l).depth ≤ (H : Int)+A.natAbs

theorem Trace.positive_tail (tr : Trace b e P H O x u n A s) (S : Chart b h P H d A)
    (hi : i < n) (hp : 0 ≤ (run b P H A s i).depth) :
    ∃ l, PositiveTail b P H A s l i := by
  induction i with
  | zero =>
    refine ⟨0, Nat.le_refl _, ?_, fun _ _ _ => by omega, .inl rfl⟩
    intro j _ hj
    rwa [show j = 0 by omega]
  | succ i ih =>
    by_cases more : 0 ≤ (run b P H A s i).depth ∧ ¬ Holds b P H A (run b P H A s i)
    · obtain ⟨l, tail⟩ := ih (by omega) more.1
      refine ⟨l, Nat.le_succ_of_le tail.le, ?_, ?_, tail.start⟩
      · intro j hj hj'
        by_cases h : j ≤ i
        · exact tail.above _ hj h
        rwa [show j = i+1 by omega]
      · intro j hj hj'
        by_cases h : j < i
        · exact tail.plain _ hj h
        rw [show j = i by omega]
        exact more.2
    refine ⟨i+1, Nat.le_refl _, ?_, fun _ _ _ => by omega, .inr ?_⟩
    · intro j hj hj'
      rwa [show j = i+1 by omega]
    · rw [run]
      by_cases hit : Holds b P H A (run b P H A s i)
      · exact (S.reset (tr.valid i (by omega)).upper hit).2.2.2.2
      have neg : (run b P H A s i).depth < 0 := Int.lt_of_not_ge (fun ge => more ⟨ge, hit⟩)
      have := negative_upper (b := b) (H := H) (A := A) neg
      have := Int.le_natAbs (a := A)
      rw [ordinary hit]
      dsimp only
      omega

theorem PositiveTail.small (tail : PositiveTail b P H A s l i) {E : Nat}
    (room : H+A.natAbs ≤ E) (fresh : Fresh b P H E A s i) :
    (run b P H A s l).depth.toNat ≤ E := by
  rcases tail.start with he | hs
  · subst l
    rcases fresh with init | ⟨j, hj, stop⟩
    · rw [run]
      omega
    rcases stop with hold | neg
    · exact False.elim (tail.plain _ (Nat.zero_le _) hj hold)
    have := tail.above j (Nat.zero_le _) (Nat.le_of_lt hj)
    omega
  omega

theorem PositiveTail.clock (tail : PositiveTail b P H A s l i) {j : Nat}
    (hj : l ≤ j) (hj' : j ≤ i) :
    (run b P H A s j).clock = (run b P H A s l).clock + (j-l) := by
  have eq := count_constant hj (fun k hk h => tail.plain k hk (Nat.lt_of_lt_of_le h hj'))
  have := run_clock b P H A s j
  have := run_clock b P H A s l
  omega

/-- At the last clock record the tentative depth, before the physical
hold subtracts P. Earlier clocks record the actual nonnegative depths. -/
def values (b P H : Nat) (A : Int) (s : State) (l i t : Nat) : Nat :=
  if t = (run b P H A s i).clock+1 then P+(run b P H A s (i+1)).depth.toNat
  else (run b P H A s (l+(t-(run b P H A s l).clock))).depth.toNat

theorem PositiveTail.input (tail : PositiveTail b P H A s l i) {j : Nat}
    (hj : l ≤ j) (hj' : j ≤ i) :
    values b P H A s l i (run b P H A s j).clock = (run b P H A s j).depth.toNat := by
  have := tail.clock hj hj'
  have := tail.clock tail.le (Nat.le_refl _)
  rw [values, if_neg (by omega),
      show l+((run b P H A s j).clock-(run b P H A s l).clock) = j by omega]

theorem PositiveTail.source (tail : PositiveTail b P H A s l i) {t : Nat}
    (lo : (run b P H A s l).clock ≤ t) (hi : t < (run b P H A s i).clock+1) :
    ∃ j, l ≤ j ∧ j ≤ i ∧ (run b P H A s j).clock = t := by
  have := tail.clock tail.le (Nat.le_refl _)
  have := tail.le
  let j := l+(t-(run b P H A s l).clock)
  have hj : l ≤ j := by unfold j; omega
  have hj' : j ≤ i := by unfold j; omega
  refine ⟨j, hj, hj', ?_⟩
  rw [tail.clock hj hj']
  unfold j
  omega

theorem PositiveTail.portion (tail : PositiveTail b P H A s l i)
    (hit : Holds b P H A (run b P H A s i)) :
    ExactPortion b A (run b P H A s l).clock ((run b P H A s i).clock+1)
      (values b P H A s l i) := by
  intro t lo hi
  obtain ⟨j, hj, hj', rfl⟩ := tail.source lo hi
  rw [tail.input hj hj']
  have rawEq : raw b H A (run b P H A s j) =
      positive b A (run b P H A s j).clock (run b P H A s j).depth.toNat :=
    if_pos (tail.above _ hj hj')
  rw [← rawEq]
  by_cases heq : j = i
  · subst j
    rw [values, if_pos rfl, run, retain hit]
    unfold Holds at hit
    dsimp only
    omega
  have plain := tail.plain j hj (by omega)
  have he : run b P H A s (j+1) =
      ⟨(run b P H A s j).clock+1, raw b H A (run b P H A s j)⟩ := ordinary plain
  have inp := tail.input (by omega : l ≤ j+1) (by omega)
  have above := tail.above (j+1) (by omega) (by omega)
  rw [he] at inp above
  dsimp only at inp above
  rw [inp, Int.toNat_of_nonneg above]

/-- The clock used for the pair counts the tentative update. In physical
coordinates the hit retains the previous clock. -/
theorem PositiveTail.first_hit (tail : PositiveTail b P H A s l i)
    (tr : Trace b e P H O x u n A s) (hi : i < n)
    (hit : Holds b P H A (run b P H A s i)) :
    PortionHit b A P (run b P H A s l).clock ((run b P H A s i).clock+1)
      (values b P H A s l i) (P-((run b P H A s i).clock+1))
      (run b P H A s (i+1)).depth.toNat := by
  have := tail.clock tail.le (Nat.le_refl _)
  refine ⟨by omega, tail.portion hit, ?_, Nat.add_sub_of_le (tr.valid i hi).clock_lt, ?_⟩
  · intro t tl th
    obtain ⟨j, hj, hj', rfl⟩ := tail.source tl th
    have := (tr.valid j (by omega)).upper
    have := tail.above j hj hj'
    rw [tail.input hj hj']
    omega
  rw [values, if_pos rfl]

open Projection

variable {entry : Nat → Nat} {allowed : Int → Prop} {N T W : Nat}

/-- Form an admissible hit pair on the last nonnegative stretch. -/
theorem Trace.hold_pair (tr : Trace b e P H O x u n A s) (S : Chart b h P H d A)
    (hi : i < n) (hit : Holds b P H A (run b P H A s i))
    (room : H+A.natAbs ≤ entry h) (fresh : Fresh b P H (entry h) A s i)
    (labels : ∀ l ≤ i, ∃ p, allowed p ∧ Normal b A (run b P H A s l) p) :
    Pair b A entry (Phases b A allowed) h (P-((run b P H A s i).clock+1))
      (run b P H A s (i+1)).depth.toNat := by
  have nonneg := (S.reset (tr.valid i hi).upper hit).1
  obtain ⟨l, tail⟩ := tr.positive_tail S hi nonneg
  obtain ⟨p, ok, norm⟩ := labels l tail.le
  have first := tail.first_hit tr hi hit
  refine ⟨(run b P H A s l).clock, (run b P H A s i).clock+1, values b P H A s l i,
    ?_, ?_, p, ok, ?_⟩
  · rw [← S.width]
    exact first
  · rw [tail.input (Nat.le_refl _) tail.le]
    exact tail.small room fresh
  have hb := S.base
  apply first.portion.phase (by omega)
  rw [tail.input (Nat.le_refl _) tail.le, Int.toNat_of_nonneg (tail.above l (Nat.le_refl _) tail.le)]
  exact norm

/-- A projected pair with positive lead is an actual early list point
at the physical time just after the signed hold. -/
theorem Trace.early_of_hold (tr : Trace b e P H (blockStart P Y 0) x u n A s)
    (S : Chart b h P H d A) (space : P*P ≤ Y) (hi : i < n)
    (hit : Holds b P H A (run b P H A s i))
    (room : H+A.natAbs ≤ entry h) (fresh : Fresh b P H (entry h) A s i)
    (labels : ∀ l ≤ i, ∃ p, allowed p ∧ Normal b A (run b P H A s l) p)
    (window : Window b A entry (Phases b A allowed) N T W) (large : N ≤ h) :
    EarlyHit b e P Y T W x := by
  have pair := tr.hold_pair S hi hit room fresh labels
  obtain ⟨pos, lead, over⟩ := window h large _ _ pair
  let τ := P-((run b P H A s i).clock+1)
  let w := (run b P H A s (i+1)).depth.toNat
  have small : (run b P H A s (i+1)).depth < P :=
    S.advance_upper (tr.valid i hi).upper
  have nonneg : 0 ≤ (run b P H A s (i+1)).depth := (S.reset (tr.valid i hi).upper hit).2.2.1
  have state : run b P H A s (i+1) = ⟨(run b P H A s i).clock, ↑w⟩ := by
    unfold w
    rw [Int.toNat_of_nonneg nonneg, run, retain hit]
  refine ⟨τ, w, u+(i+1), pos, lead, over, ?_⟩
  rw [tr.actual _ hi, state]
  exact terminal_position space (Nat.add_sub_of_le (tr.valid i hi).clock_lt)
    (by unfold w; omega)

end Chart

namespace Projection

variable {r : Obstruction.Row} {A : Int} {N h E : Nat}

/-- A union of normalized groups in one checked row. -/
def RowLabel (r : Obstruction.Row) (allow : Nat → Prop) (p : Int) : Prop :=
  ∃ k : Nat, allow (k % r.groups) ∧ p = ↑(2^k*r.x : Nat)

def RowClass (r : Obstruction.Row) (A : Int) : Restriction :=
  Phases r.b A (RowLabel r (fun _ => True))

/-- The matched prefix contains a multiple of the group count. -/
theorem closed_groups (hr : r ∈ Obstruction.rows) (hh : 8 ≤ h) (allow : Nat → Prop) :
    Closed r.b h E (Phases r.b A (RowLabel r allow)) := by
  apply closed_phases
  rintro p ⟨k, ok, rfl⟩
  refine ⟨pivot r.b h+k, ?_, ?_⟩
  · have hd : r.groups ∣ pivot r.b h :=
      Nat.dvd_mul_left_of_dvd (Obstruction.groups_dvd_width hr hh) _
    rwa [← Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add]
  rw [Nat.pow_add, Nat.mul_assoc, Int.ofNat_mul (2^pivot r.b h), Int.natCast_pow, Int.ofNat_two]

/-- On a checked row the only open comparison inputs for this projection
are the last-cell estimates and the exclusion of deadline hits. -/
theorem row_window (hr : r ∈ Obstruction.rows) (hb : 2 ≤ r.b)
    (est : ∀ h ≥ N, CellEstimate r.b A square (RowClass r A) h)
    (positive : ∀ h ≥ N, PositiveAt r.b A square (RowClass r A) h) :
    ∃ n T W : Nat, Window r.b A square (RowClass r A) n T W := by
  apply square_window (N := N+8) hb (fun h hh => est h (by omega)) _
    (fun h hh => positive h (by omega))
  intro h hh
  exact closed_groups hr (by omega) (fun _ => True)

end Projection

open Projection

namespace FiniteEntrance

variable {r : Obstruction.Row} {e d0 h Y x t u k time N T W : Nat} {A : Int}

/-- A signed mark in block zero yields an actual early hit, provided it
belongs to a fresh comparison stretch. The initial exponent is supplied
by the stable negative phase of the physical start. -/
theorem FirstEntry.early_of_mark (E : FirstEntry r.b e h Y x 0 A t u)
    (edge : BridgeBoundary r.b e d0 h Y A) (hb : 3 ≤ r.b)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (mark : BlockMark r.b e h Y x A 0 time)
    (room : (r.b-1)*h+A.natAbs ≤ square h)
    (fresh : Chart.Fresh r.b (r.b^h) ((r.b-1)*h) (square h) A (Chart.enter (r.b^h) u)
      (time-(t+1)))
    (window : Window r.b A square (RowClass r A) N T W) (large : N ≤ h) :
    EarlyHit r.b e (r.b^h) Y T W x := by
  obtain ⟨hj, t', u', _, F, tr, i, hi, ht, hold⟩ := mark
  obtain ⟨rfl, rfl⟩ := E.unique F
  obtain ⟨d, S, _⟩ := edge.chart hb hj
  simp only [Int.ofNat_zero, Int.add_zero] at S tr hold
  rw [show time-(t+1) = i by omega] at fresh
  have space : r.b^h*r.b^h ≤ Y := Nat.le_trans (Nat.le_mul_of_pos_left _ hj)
    (edge.room (by omega))
  refine tr.early_of_hold S space hi hold room fresh ?_ window large
  intro l _
  have hn := E.normal_at edge hb hj phase l
  simp only [stateAt, Int.ofNat_zero, Int.add_zero] at hn
  exact ⟨_, ⟨_, trivial, rfl⟩, hn⟩

/-- A second signed mark is always fresh, regardless of the incoming
depth. This covers entries near the left side of the final block. -/
theorem BlockMark.early_of_previous (mark : BlockMark r.b e h Y x A 0 time)
    (edge : BridgeBoundary r.b e d0 h Y A) (hb : 3 ≤ r.b)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (prev : ∃ v < time, BlockMark r.b e h Y x A 0 v)
    (room : (r.b-1)*h+A.natAbs ≤ square h)
    (window : Window r.b A square (RowClass r A) N T W) (large : N ≤ h) :
    EarlyHit r.b e (r.b^h) Y T W x := by
  obtain ⟨v, hv, _, t, u, _, E, _, i, _, hi, hold⟩ := prev
  simp only [Int.ofNat_zero, Int.add_zero] at hold
  exact E.early_of_mark edge hb phase mark room (.inr ⟨i, by omega, .inl hold⟩) window large

/-- The remaining physical target before using the projected rectangle. -/
def FreshMark (b e h Y x : Nat) (A : Int) : Prop :=
  ∃ t u time, FirstEntry b e h Y x 0 A t u ∧ BlockMark b e h Y x A 0 time ∧
    Chart.Fresh b (b^h) ((b-1)*h) (square h) A (Chart.enter (b^h) u) (time-(t+1))

theorem FirstEntry.fresh_of_right {b : Nat} (E : FirstEntry b e h Y x 0 A t u)
    (right : b^h ≤ u+1+square h) (mark : BlockMark b e h Y x A 0 time) :
    FreshMark b e h Y x A := by
  refine ⟨t, u, time, E, mark, .inl ?_⟩
  simp only [Chart.enter]
  omega

theorem BlockMark.fresh_of_previous {b : Nat} (mark : BlockMark b e h Y x A 0 time)
    (prev : ∃ v < time, BlockMark b e h Y x A 0 v) : FreshMark b e h Y x A := by
  obtain ⟨v, hv, _, t, u, _, E, _, i, _, hi, hold⟩ := prev
  simp only [Int.ofNat_zero, Int.add_zero] at hold
  exact ⟨t, u, time, E, mark, .inr ⟨i, by omega, .inl hold⟩⟩

/-- The rectangle dimensions and cutoff are independent of the drift,
placement and physical start. Only the explicit comparison estimates
are used to choose them. -/
theorem eventual_capture (hr : r ∈ Obstruction.rows) (hb : 3 ≤ r.b)
    (est : ∀ h ≥ N, CellEstimate r.b A square (RowClass r A) h)
    (positive : ∀ h ≥ N, PositiveAt r.b A square (RowClass r A) h) :
    ∃ n T W : Nat, ∀ h ≥ n, ∀ {e d0 Y x k : Nat},
      BridgeBoundary r.b e d0 h Y A →
      (2^k*r.x+(x+e)) % (r.b-1) = 0 → FreshMark r.b e h Y x A →
      EarlyHit r.b e (r.b^h) Y T W x := by
  have hb2 : 2 ≤ r.b := by omega
  obtain ⟨n, T, W, win⟩ := row_window hr hb2 est positive
  obtain ⟨m, fit⟩ := square_room hb2 (A.natAbs : Int)
  refine ⟨n+m, T, W, ?_⟩
  intro h hh e d0 Y x k edge phase fresh
  obtain ⟨t, u, time, E, mark, ok⟩ := fresh
  have room := (fit h (by omega)).1
  rw [Nat.mul_succ, Int.toNat_ofNat] at room
  exact E.early_of_mark edge hb phase mark (by omega) ok win (by omega)

end FiniteEntrance
end Classification.General
