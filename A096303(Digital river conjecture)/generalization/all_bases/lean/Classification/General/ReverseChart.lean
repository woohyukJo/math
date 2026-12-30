import Classification.General.ReversePivot
import Classification.General.ChartTrace

/-! Bounds for the negative part of a signed chart. Between two
nonnegative inputs the right offset follows a reverse word whose clock
is the complement of the signed clock. A new word can be started at
every nonnegative input, including a signed hold. -/
namespace Classification.General

namespace Reverse

/-- A word ending in X, just before the next possible step at clock t-1. -/
def Reach (b : Nat) (a : Int) (F t X : Nat) : Prop :=
  ∃ (hi : Nat) (x : Nat → Nat), t ≤ hi ∧ Segment b a F t hi x ∧ x hi ≤ F ∧ x t = X

variable {b F t X Y B : Nat} {a : Int}

theorem Reach.start (h : X ≤ F) : Reach b a F t X :=
  ⟨t, fun _ => X, Nat.le_refl _, fun _ _ _ => .inl h, h, rfl⟩

theorem Reach.bound (h : Reach b a F t X) (limit : Bounded b a F B) : X < B := by
  obtain ⟨hi, x, le, seg, init, rfl⟩ := h
  exact limit le seg init

theorem Reach.step (h : Reach b a F (t+1) X)
    (next : Y ≤ F ∨ (Y : Int)+digits b t ≤ (X : Int)+digits b X+a) :
    Reach b a F t Y := by
  obtain ⟨hi, x, le, seg, init, rfl⟩ := h
  let y := fun i => if i = t then Y else x i
  refine ⟨hi, y, by omega, ?_, ?_, if_pos rfl⟩
  · intro i hlo hhi
    rw [show y (i+1) = x (i+1) from if_neg (by omega)]
    by_cases he : i = t
    · subst i
      rw [show y t = Y from if_pos rfl]
      rcases next with small | update
      · exact .inl small
      exact .inr ⟨_, Nat.le_refl _, update⟩
    rw [show y i = x i from if_neg he]
    exact seg i (by omega) hhi
  · rwa [show y hi = x hi from if_neg (by omega)]

end Reverse

namespace Chart

def deficit (s : State) : Nat := (-1-s.depth).toNat

variable {b h P H d F B : Nat} {A a : Int} {s : State} (S : Chart b h P H d A)

theorem deficit_lt_iff : deficit s < B ↔ -(B : Int) ≤ s.depth ∧ 0 < B := by
  unfold deficit
  omega

include S

/-- A negative depth is `-1-y`. Complementing the actual clock digit
sum produces the decreasing cost exactly, with coefficient `-A`. -/
theorem deficit_negative (hs : Valid P s) (hn : s.depth < 0) :
    deficit (advance b P H A s) =
      ((deficit s : Int)+digits b (deficit s)-A-digits b (P-1-(s.clock+1))).toNat := by
  have ht := hs.inside
  rw [cell, if_neg (by omega)] at ht
  have hb := S.base
  have comp : digits b (P-1-(s.clock+1)) + digits b (s.clock+1) = H := by
    rw [S.width, S.height]
    exact digits_complement (by omega : 2 ≤ b) h _ (by rwa [← S.width])
  rw [deficit, ordinary (S.no_negative_hold hn), raw, if_neg (by omega), negative]
  simp only [deficit]
  omega

theorem advance_reach (hs : Valid P s) (hf : (H : Int)-A ≤ F) (ha : -A ≤ a)
    (prev : Reverse.Reach b a F (P-1-s.clock) (deficit s)) :
    Reverse.Reach b a F (P-1-(advance b P H A s).clock) (deficit (advance b P H A s)) := by
  by_cases hn : s.depth < 0
  · have ht := hs.inside
    rw [cell, if_neg (by omega)] at ht
    rw [show P-1-s.clock = P-1-(s.clock+1)+1 by omega] at prev
    rw [S.deficit_negative hs hn, ordinary (S.no_negative_hold hn)]
    apply prev.step
    omega
  apply Reverse.Reach.start
  by_cases hh : Holds b P H A s
  · have := (S.reset hs.upper hh).2.2.1
    unfold deficit
    omega
  have := S.digit_bound hs.clock_lt
  rw [deficit, ordinary hh, raw, if_pos (by omega), positive]
  dsimp only
  omega

variable {e O x u n : Nat}

/-- Close the negative-depth hypothesis simultaneously with the proof
that the coordinates are correct. The final output is bounded as well. -/
theorem trace_of_reverse (rule : LocalRule b e P d O)
    (start : term b e x u = O+position P s) (upper : s.depth < P)
    (inside : ∀ i, i < n → term b e x (u+i) < O+P*P)
    (init : deficit s ≤ F) (hf : (H : Int)-A ≤ F) (ha : -A ≤ a)
    (limit : Reverse.Bounded b a F B) (room : B ≤ P) :
    Trace b e P H O x u n A s ∧
      ∀ i, i ≤ n → -(B : Int) ≤ (run b P H A s i).depth := by
  have both (i : Nat) (hi : i ≤ n) :
      term b e x (u+i) = O+position P (run b P H A s i) ∧
      Reverse.Reach b a F (P-1-(run b P H A s i).clock) (deficit (run b P H A s i)) := by
    induction i with
    | zero => exact ⟨start, Reverse.Reach.start init⟩
    | succ i ih =>
      obtain ⟨actual, prev⟩ := ih (by omega)
      have hlow := (deficit_lt_iff.mp (prev.bound limit)).1
      have hin := inside i hi
      rw [actual] at hin
      have hs := Valid.of_position (by omega : -(P : Int) ≤ (run b P H A s i).depth)
        (S.run_upper upper i) (by omega)
      rw [Nat.add_succ, term, actual, rule _ hs.in_block, S.step_position hs.lower hs.upper]
      exact ⟨rfl, S.advance_reach hs hf ha prev⟩
  have low (i : Nat) (hi : i ≤ n) := (deficit_lt_iff.mp ((both i hi).2.bound limit)).1
  refine ⟨⟨?_, fun i hi => (both i hi).1⟩, low⟩
  intro i hi
  have := low i (Nat.le_of_lt hi)
  have hin := inside i hi
  rw [(both i (Nat.le_of_lt hi)).1] at hin
  exact Valid.of_position (by omega) (S.run_upper upper i) (by omega)

end Chart

open FiniteEntrance

/-- The complete signed trace from entry into block j+1 to entry into
block j, with a quantitative negative-depth bound at every state. -/
structure BlockTrace (b e h Y x j t u t' u' B : Nat) (A : Int) : Prop where
  earlier : t < t'
  trace : Chart.Trace b e (b^h) ((b-1)*h) (blockStart (b^h) Y (j+1)) x (t+1) (t'-t)
    (A+↑(j+1)) (Chart.enter (b^h) u)
  exit : Chart.position (b^h)
    (Chart.run b (b^h) ((b-1)*h) (A+↑(j+1)) (Chart.enter (b^h) u) (t'-t)) = b^h*b^h+u'
  lower : ∀ i, i ≤ t'-t → -(B : Int) ≤
    (Chart.run b (b^h) ((b-1)*h) (A+↑(j+1)) (Chart.enter (b^h) u) i).depth

variable {b e h d0 Y x j t u t' u' B : Nat} {A : Int}

theorem BridgeBoundary.trace_from_entry (edge : BridgeBoundary b e d0 h Y A) (hb : 3 ≤ b)
    (hj : j < b) (E : FirstEntry b e h Y x j A t u) {n : Nat}
    (inside : ∀ i, i < n → term b e x (t+1+i) < blockStart (b^h) Y j + b^h*b^h)
    (limit : Reverse.Bounded b (-A) ((b-1)*h+A.natAbs) B) (room : B ≤ b^h) :
    Chart.Trace b e (b^h) ((b-1)*h) (blockStart (b^h) Y j) x (t+1) n (A+j) (Chart.enter (b^h) u) ∧
    ∀ i, i ≤ n → -(B : Int) ≤ (Chart.run b (b^h) ((b-1)*h) (A+j) (Chart.enter (b^h) u) i).depth := by
  obtain ⟨d, S, rule⟩ := edge.chart hb hj
  have hA : -A ≤ (A.natAbs : Int) := by simpa using (Int.le_natAbs (a := -A))
  have init : Chart.deficit (Chart.enter (b^h) u) ≤ (b-1)*h+A.natAbs := by
    have := E.bound
    simp only [Chart.deficit, Chart.enter]
    omega
  have start : term b e x (t+1) =
      blockStart (b^h) Y j + Chart.position (b^h) (Chart.enter (b^h) u) := by
    rw [Chart.position_enter, E.hit]
  exact S.trace_of_reverse rule start (by simp only [Chart.enter]; omega)
    inside init (by omega) (by omega : -(A+j) ≤ -A) limit room

theorem BridgeBoundary.block_trace (edge : BridgeBoundary b e d0 h Y A) (hb : 3 ≤ b)
    (hj : j+2 ≤ b) (E : FirstEntry b e h Y x (j+1) A t u) (F : FirstEntry b e h Y x j A t' u')
    (limit : Reverse.Bounded b (-A) ((b-1)*h+A.natAbs) B) (room : B ≤ b^h) :
    BlockTrace b e h Y x j t u t' u' B A := by
  have hblocks := Nat.le_trans (Nat.mul_le_mul_right (b^h*b^h) hj) (edge.room (by omega))
  have adjacent := blockStart_preceding hblocks
  have inside (i : Nat) (hi : i < t'-t) :
      term b e x (t+1+i) < blockStart (b^h) Y (j+1) + b^h*b^h := by
    rw [adjacent]
    exact F.before _ (by omega)
  obtain ⟨_, lower⟩ := edge.trace_from_entry hb (by omega : j+1 < b) E inside limit room
  obtain ⟨earlier, tr, last⟩ := edge.trace_between_entries hb hj E F
    (fun i hi => by have := lower i (Nat.le_of_lt hi); omega)
  exact ⟨earlier, tr, last, lower⟩

/-- At the earlier possible exit clock the offset at the next entrance
is strictly smaller than the bound for the negative depth. -/
theorem BlockTrace.exit_cases (tr : BlockTrace b e h Y x j t u t' u' B A)
    (edge : BridgeBoundary b e d0 h Y A) (hb : 3 ≤ b) (hj : j+2 ≤ b) (room : B ≤ b^h) :
    let s := Chart.run b (b^h) ((b-1)*h) (A+↑(j+1)) (Chart.enter (b^h) u) (t'-t)
    (s.clock = b^h ∧ s.depth = (Chart.enter (b^h) u').depth) ∨
    (s.clock+1 = b^h ∧ s.depth = -1-(u' : Int) ∧ u' < B) := by
  obtain ⟨d, S, _⟩ := edge.chart hb (by omega : j+1 < b)
  have earlier := tr.earlier
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t'-t ≠ 0)
  have last := tr.exit
  have low := tr.lower (t'-t) (Nat.le_refl _)
  dsimp only
  rw [hi, Chart.run] at last low ⊢
  rcases S.exit_clock (tr.trace.valid i (by omega)) (by omega) last with eq | ⟨hc, hd⟩
  · exact .inl eq
  exact .inr ⟨hc, hd, by omega⟩

/-- Uniform estimates for `trace_from_entry`, including the final block. -/
theorem eventual_reverse_bounds (hb : 3 ≤ b) (A : Int) {k : Nat} (hk : 0 < k) :
    ∃ N : Nat, ∀ h ≥ N, Reverse.Bounded b (-A) ((b-1)*h+A.natAbs) ((b-1)*h+h/k) ∧
      (b-1)*h+h/k ≤ b^h := by
  have hb2 : 2 ≤ b := by omega
  obtain ⟨N, bound⟩ := Reverse.affine_tight hb2 (-A) (by omega : 0 < b-1) A.natAbs hk
  refine ⟨N+1, ?_⟩
  intro h hh
  have large := pow_margin hb2 (by omega : 0 < h)
  have := Nat.div_le_self h k
  exact ⟨bound h (by omega), by omega⟩

/-- At all sufficiently large heights the slack above H is at most
h/k, simultaneously in every block and for every pair of entries. -/
theorem eventual_tight_block_traces (hb : 3 ≤ b) (A : Int) {k : Nat} (hk : 0 < k) :
    ∃ N : Nat, ∀ h ≥ N, ∀ {e d0 Y x j t u t' u' : Nat},
      BridgeBoundary b e d0 h Y A → j+2 ≤ b →
      FirstEntry b e h Y x (j+1) A t u → FirstEntry b e h Y x j A t' u' →
      BlockTrace b e h Y x j t u t' u' ((b-1)*h+h/k) A := by
  obtain ⟨N, bound⟩ := eventual_reverse_bounds hb A hk
  refine ⟨N, ?_⟩
  intro h hh e d0 Y x j t u t' u' edge hj E F
  exact edge.block_trace hb hj E F (bound h hh).1 (bound h hh).2

/-- A single height threshold works simultaneously for every path and
every pair of adjacent entries on every bridge boundary. -/
theorem eventual_block_traces (hb : 3 ≤ b) (A : Int) :
    ∃ N : Nat, ∀ h ≥ N, ∀ {e d0 Y x j t u t' u' : Nat},
      BridgeBoundary b e d0 h Y A → j+2 ≤ b →
      FirstEntry b e h Y x (j+1) A t u → FirstEntry b e h Y x j A t' u' →
      BlockTrace b e h Y x j t u t' u' (b^h) A := by
  obtain ⟨N, bound⟩ := Reverse.affine_bound (by omega : 2 ≤ b) (-A) (b-1) A.natAbs
  refine ⟨N, ?_⟩
  intro h hh e d0 Y x j t u t' u' edge hj E F
  exact edge.block_trace hb hj E F (bound h hh) (Nat.le_refl _)

end Classification.General
