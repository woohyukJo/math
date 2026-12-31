import Classification.General.AlignedLaunch
import Classification.General.LeftLaunch

/-!
Read an unheld interval from an actual signed run. If all holds occur
at or before clock U, their *total* count translates each clock from
U onwards to the input index after its final possible hold.
-/
namespace Classification.General.FiniteEntrance

open Chart Projection Physical

variable {b h e Y x j t u i n U : Nat} {A : Int}

theorem state_clock (b h : Nat) (A : Int) (j u n : Nat) :
    (stateAt b h A j u n).clock + countAt b h A j u n = n := by
  simpa only [enter, Nat.zero_add] using
    run_clock b (b^h) ((b-1)*h) (A+j) (enter (b^h) u) n

theorem countAt_mono (b h : Nat) (A : Int) (j u : Nat) (le : i ≤ n) :
    countAt b h A j u i ≤ countAt b h A j u n := by
  obtain ⟨m,rfl⟩ := Nat.le.dest le
  clear le
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    apply Nat.le_trans ih
    rw [Nat.add_succ]
    unfold countAt
    rw [holdCount]
    exact Nat.le_add_right _ _

/-- A bound on the signed input clocks of all physical marks. -/
def MarksThrough (b e h Y x j t u U : Nat) (A : Int) : Prop :=
  ∀ s, BlockMark b e h Y x A j s →
    (stateAt b h A j u (s-(t+1))).clock ≤ U

/-- The shift from clock to physical index is constant throughout
the unheld interval, including its first input. -/
def tailDepth (b h : Nat) (A : Int) (j u n : Nat) (v : Nat) :=
  (stateAt b h A j u (v + countAt b h A j u n)).depth

theorem FirstEntry.ordinary_after (E : FirstEntry b e h Y x j A t u)
    (hj : j < b)
    (tr : Trace b e (b^h) ((b-1)*h) (blockStart (b^h) Y j) x (t+1) n
      (A+j) (enter (b^h) u))
    (quiet : MarksThrough b e h Y x j t u U A) :
    ∀ i, U+countAt b h A j u n ≤ i → i < n →
      ¬ Holds b (b^h) ((b-1)*h) (A+j) (stateAt b h A j u i) := by
  intro i lo hi hit
  have mark := quiet _ ((E.mark_iff hj tr hi).mpr hit)
  rw [Nat.add_sub_cancel_left] at mark
  have le : countAt b h A j u (i+1) ≤ countAt b h A j u n := countAt_mono b h A j u hi
  have next : countAt b h A j u (i+1) = countAt b h A j u i + 1 := by
    unfold stateAt at hit
    rw [countAt,holdCount,if_pos hit]
    rfl
  have := state_clock b h A j u i
  omega

variable {r : Obstruction.Row} {d0 k t' u' g time I M : Nat} {allow : Nat → Prop}

/-- On a full clock crossing the exact final count determines the
normalized group for the entire tail. The chart need only be ordinary
from index U plus that count onwards. -/
theorem FirstEntry.free_of_count (E : FirstEntry r.b e h Y x j A t u)
    (edge : BridgeBoundary r.b e d0 h Y A) (hb : 3 ≤ r.b) (hj : j < r.b)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (full : (stateAt r.b h A j u n).clock = r.b^h)
    (allowed : allow (preGroup r h k A j t u n))
    (plain : ∀ i, U+countAt r.b h A j u n ≤ i → i < n →
      ¬ Holds r.b (r.b^h) ((r.b-1)*h) (A+j) (stateAt r.b h A j u i)) :
    Launch.Free r.b h (A+j) (RowLabel r allow) (tailDepth r.b h A j u n) U (r.b^h) := by
  obtain ⟨d,S,_⟩ := edge.chart hb hj
  let c := countAt r.b h A j u n
  have endtime : r.b^h + c = n := by
    rw [← full]
    exact state_clock _ _ _ _ _ _
  have at_clock (v : Nat) (lo : U ≤ v) (hi : v ≤ r.b^h) :
      countAt r.b h A j u (v+c) = c ∧
      stateAt r.b h A j u (v+c) = ⟨v,tailDepth r.b h A j u n v⟩ := by
    have eq : countAt r.b h A j u (v+c) = c := by
      symm
      apply Chart.count_constant (by omega : v+c ≤ n)
      exact fun i l z => plain i (by change U+c ≤ i; omega) z
    have clock := state_clock r.b h A j u (v+c)
    rw [eq] at clock
    refine ⟨eq,?_⟩
    change stateAt r.b h A j u (v+c) = ⟨v,(stateAt r.b h A j u (v+c)).depth⟩
    have eqv := Nat.add_right_cancel clock
    exact congrArg (fun s => State.mk s (stateAt r.b h A j u (v+c)).depth) eqv
  constructor
  · intro v _ _
    exact S.run_upper (s := enter (r.b^h) u) (by simp only [enter]; omega) (v+c)
  · intro v lo hi
    obtain ⟨same,eq⟩ := at_clock v lo hi
    have norm := E.normal_at edge hb hj phase (v+c)
    rw [eq,same] at norm
    exact ⟨_,⟨_,allowed,rfl⟩,norm⟩
  intro v lo hi
  have no := plain (v+c) (by change U+c ≤ _; omega) (by omega)
  have step : stateAt r.b h A j u (v+c+1) =
      advance r.b (r.b^h) ((r.b-1)*h) (A+j) (stateAt r.b h A j u (v+c)) := by
    rw [stateAt,run]
    rfl
  change (stateAt r.b h A j u (v+1+c)).depth = _
  rw [Nat.add_right_comm v 1 c,step,ordinary no,(at_clock v lo (Nat.le_of_lt hi)).2]

private theorem close_of_small (hb : 11 ≤ b) {z : Int} (low : -(smallWidth b h : Int) ≤ z) :
    WaitLevel.Close b 0 h z := by
  have := Nat.mul_le_mul_right h (by omega : 4 ≤ b-1)
  unfold smallWidth at low
  unfold WaitLevel.Close
  omega

/-- Extract a free signed tail for any collection of normalized
groups containing the one specified by the final hold count. -/
theorem FirstEntry.free_tail_restricted (E : FirstEntry r.b e h Y x (j+1) A t u)
    (edge : BridgeBoundary r.b e d0 h Y A) (hb : 11 ≤ r.b) (hj : j+2 ≤ r.b)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (tr : BlockTrace r.b e h Y x j t u t' u' (smallWidth r.b h) A) (lt : U < r.b^h)
    (quiet : MarksThrough r.b e h Y x (j+1) t u U A)
    (allowed : allow (preGroup r h k A (j+1) t u (t'-t))) :
    u' < smallWidth r.b h ∨
    ∃ X, Launch.Free r.b h (A+↑(j+1)) (RowLabel r allow) X U (r.b^h) ∧
      WaitLevel.Close r.b 0 h (X U) ∧ 0 ≤ X (r.b^h-1) ∧ X (r.b^h) = ↑(r.b^h : Nat)-1-u' := by
  have room : smallWidth r.b h ≤ r.b^h := by
    by_cases zero : h = 0
    · simp [zero,smallWidth]
    exact pow_margin (by omega) (by omega)
  rcases tr.exit_cases edge (by omega) hj room with ⟨clock,depth⟩|early
  · have full : (stateAt r.b h A (j+1) u (t'-t)).clock = r.b^h := clock
    have endtime := state_clock r.b h A (j+1) u (t'-t)
    rw [full] at endtime
    have free := E.free_of_count edge (by omega) (by omega) phase full allowed
      (E.ordinary_after (by omega) tr.trace quiet)
    right
    refine ⟨_,free,?_,?_,?_⟩
    · apply close_of_small hb
      exact tr.lower (U + countAt r.b h A (j+1) u (t'-t)) (by omega)
    · let i := r.b^h-1 + countAt r.b h A (j+1) u (t'-t)
      have hi : i < t'-t := by unfold i; omega
      have inside : cell (stateAt r.b h A (j+1) u i) < r.b^h := (tr.trace.valid i hi).inside
      have count := countAt_mono r.b h A (j+1) u (Nat.le_of_lt hi)
      have ticks := state_clock r.b h A (j+1) u i
      change 0 ≤ (stateAt r.b h A (j+1) u i).depth
      unfold cell at inside
      split at inside
      · assumption
      unfold i at *
      omega
    · rw [tailDepth,endtime]
      exact depth
  exact .inl early.2.2

theorem FirstEntry.free_tail (E : FirstEntry r.b e h Y x (j+1) A t u)
    (edge : BridgeBoundary r.b e d0 h Y A) (hb : 11 ≤ r.b) (hj : j+2 ≤ r.b)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (tr : BlockTrace r.b e h Y x j t u t' u' (smallWidth r.b h) A) (lt : U < r.b^h)
    (quiet : MarksThrough r.b e h Y x (j+1) t u U A) :
    u' < smallWidth r.b h ∨
    ∃ X, Launch.Free r.b h (A+↑(j+1)) (RowLabel r (fun _ => True)) X U (r.b^h) ∧
      WaitLevel.Close r.b 0 h (X U) ∧ 0 ≤ X (r.b^h-1) ∧ X (r.b^h) = ↑(r.b^h : Nat)-1-u' :=
  E.free_tail_restricted edge hb hj phase tr lt quiet (allow := fun _ => True) trivial

/-- A last mark in group g leaves the unheld interval in the
successor group, even when it retained the clock U itself. -/
theorem GroupAt.free_tail (tag : GroupAt r e h Y x k A (j+1) time g)
    (E : FirstEntry r.b e h Y x (j+1) A t u)
    (edge : BridgeBoundary r.b e d0 h Y A) (hb : 11 ≤ r.b) (hj : j+2 ≤ r.b)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (tr : BlockTrace r.b e h Y x j t u t' u' (smallWidth r.b h) A) (lt : U < r.b^h)
    (last : LastMarked (BlockMark r.b e h Y x A) (j+1) time)
    (early : (stateAt r.b h A (j+1) u (time-(t+1))).clock ≤ U) :
    u' < smallWidth r.b h ∨
    ∃ X, Launch.Free r.b h (A+↑(j+1)) (Matched.Group r (Obstruction.nextGroup r.table g))
        X U (r.b^h) ∧
      WaitLevel.Close r.b 0 h (X U) ∧ 0 ≤ X (r.b^h-1) ∧ X (r.b^h) = ↑(r.b^h : Nat)-1-u' := by
  obtain ⟨i,_,_,hg,finalCount⟩ := tag.of_last E tr last
  apply E.free_tail_restricted (allow := fun i => i = Obstruction.nextGroup r.table g)
    edge hb hj phase tr lt
  · intro s mark
    exact Nat.le_trans (run_clock_mono _ _ _ _ _ (Nat.sub_le_sub_right (last.2 s mark) (t+1)))
      early
  rw [hg,preGroup,preGroup,finalCount]
  change _ = (((k+(t+1)+countAt r.b h A (j+1) u i) % r.groups + 1) % r.groups)
  rw [Nat.mod_add_mod, ← Nat.add_assoc (k+(t+1))]

/-- While the signed clock is below P, the reverse comparison
controls the depth regardless of how many input clocks repeated.
A negative input is ordinary and cannot pass clock P-1 unnoticed. -/
theorem FirstEntry.depth_at_clock {F B : Nat} (E : FirstEntry b e h Y x j A t u)
    (edge : BridgeBoundary b e d0 h Y A) (hb : 3 ≤ b) (hj : j < b)
    (limit : Reverse.Bounded b (-A) F B) (floor : (b-1)*h+A.natAbs ≤ F)
    (room : B ≤ b^h) (early : (stateAt b h A j u i).clock < b^h) :
    -(B : Int) ≤ (stateAt b h A j u i).depth := by
  obtain ⟨d,S,_⟩ := edge.chart hb hj
  have cost : -A ≤ (A.natAbs : Int) := by simpa using Int.le_natAbs (a := -A)
  suffices reach : Reverse.Reach b (-A) F (b^h-1-(stateAt b h A j u i).clock)
      (deficit (stateAt b h A j u i)) from (deficit_lt_iff.mp (reach.bound limit)).1
  induction i with
  | zero =>
    apply Reverse.Reach.start
    have bound := E.bound
    simp only [deficit,stateAt,run,enter]
    omega
  | succ i ih =>
    have step : stateAt b h A j u (i+1) =
        advance b (b^h) ((b-1)*h) (A+j) (stateAt b h A j u i) := rfl
    have small : (stateAt b h A j u i).clock < b^h :=
      Nat.lt_of_le_of_lt (run_clock_mono _ _ _ _ _ (Nat.le_succ _)) early
    have prior := ih small
    have valid : Valid (b^h) (stateAt b h A j u i) := by
      have lower := (deficit_lt_iff.mp (prior.bound limit)).1
      refine ⟨by omega,S.run_upper (s := enter (b^h) u) (by simp only [enter]; omega) i,?_⟩
      unfold cell
      split
      · exact small
      rename_i neg
      rw [step,ordinary (S.no_negative_hold (Int.lt_of_not_ge neg))] at early
      exact early
    rw [step]
    exact S.advance_reach valid (by omega) (by omega) prior

/-- A hold is physical whenever its clock, rather than its input
index, is below P. This includes the last possible input after any
number of resets. -/
theorem FirstEntry.mark_of_clock_hold {F B : Nat} (E : FirstEntry b e h Y x j A t u)
    (edge : BridgeBoundary b e d0 h Y A) (hb : 3 ≤ b) (hj : j < b)
    (limit : Reverse.Bounded b (-A) F B) (floor : (b-1)*h+A.natAbs ≤ F)
    (room : B ≤ b^h) (early : (stateAt b h A j u i).clock < b^h)
    (hit : Holds b (b^h) ((b-1)*h) (A+j) (stateAt b h A j u i)) :
    BlockMark b e h Y x A j (t+1+i) := by
  obtain ⟨d,S,rule⟩ := edge.chart hb hj
  have clock {l : Nat} (hl : l ≤ i) : (stateAt b h A j u l).clock < b^h :=
    Nat.lt_of_le_of_lt (run_clock_mono _ _ _ _ _ hl) early
  have valid (l : Nat) (hl : l ≤ i) : Valid (b^h) (stateAt b h A j u l) := by
    have lower := E.depth_at_clock edge hb hj limit floor room (clock hl)
    refine ⟨by omega,S.run_upper (s := enter (b^h) u) (by simp only [enter]; omega) l,?_⟩
    unfold cell
    split
    · exact clock hl
    rename_i neg
    have no := S.no_negative_hold (Int.lt_of_not_ge neg)
    have later : l < i := Nat.lt_of_le_of_ne hl (fun eq => no (eq.symm ▸ hit))
    have next := clock (show l+1 ≤ i from later)
    change (advance b (b^h) ((b-1)*h) (A+j) (stateAt b h A j u l)).clock < _ at next
    rw [ordinary no] at next
    exact next
  have tr := S.trace_of_valid_inputs (s := enter (b^h) u) (x := x) (u := t+1) (n := i+1)
    rule (by rw [position_enter, E.hit]) (fun l hl => valid l (by omega))
  exact (E.mark_iff hj tr (Nat.lt_succ_self i)).mpr hit

/-- In particular every hold in the first P inputs is physical. -/
theorem FirstEntry.mark_of_early_hold {F B : Nat} (E : FirstEntry b e h Y x j A t u)
    (edge : BridgeBoundary b e d0 h Y A) (hb : 3 ≤ b) (hj : j < b)
    (limit : Reverse.Bounded b (-A) F B) (floor : (b-1)*h+A.natAbs ≤ F)
    (room : B ≤ b^h) (early : i < b^h)
    (hit : Holds b (b^h) ((b-1)*h) (A+j) (stateAt b h A j u i)) :
    BlockMark b e h Y x A j (t+1+i) := by
  have := state_clock b h A j u i
  exact E.mark_of_clock_hold edge hb hj limit floor room (by omega) hit

/-- In block zero we need no following block trace. In the absence of
a mark, even the signed step at a possible early negative exit is
ordinary. The comparison can therefore run to clock P. -/
theorem FirstEntry.zero_free (E : FirstEntry r.b e h Y x 0 A t u)
    (edge : BridgeBoundary r.b e d0 h Y A) (hb : 11 ≤ r.b)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0) (ready : WaitLevel.Ready r.b A h)
    (none : ∀ s, ¬ BlockMark r.b e h Y x A 0 s) :
    ∃ X, Launch.Free r.b h A (RowLabel r (fun _ => True)) X 0 (r.b^h) ∧
      WaitLevel.Close r.b 0 h (X 0) ∧ X 0 = ↑(r.b^h : Nat)-1-u := by
  have limit : Reverse.Bounded r.b (-A) ((r.b-1)*h+(A.natAbs+2)) ((r.b-1)*h+h/4) :=
    ready.bound h (Nat.le_refl _)
  have room : (r.b-1)*h+h/4 ≤ r.b^h := by
    have := pow_margin (by omega : 2 ≤ r.b) ready.pos
    omega
  have plain (i : Nat) (hi : i < r.b^h) :
      ¬ Holds r.b (r.b^h) ((r.b-1)*h) (A+↑(0 : Nat)) (stateAt r.b h A 0 u i) :=
    fun hit => none _ (E.mark_of_early_hold edge (by omega) (by omega) limit
      (by omega) room hi hit)
  have zero : countAt r.b h A 0 u (r.b^h) = 0 :=
    Chart.count_constant (Nat.zero_le _) (fun i _ hi => plain i hi)
  have full := state_clock r.b h A 0 u (r.b^h)
  rw [zero,Nat.add_zero] at full
  have free := E.free_of_count (U := 0) (allow := fun _ => True) edge (by omega)
    (by omega) phase full trivial (fun i _ => plain i)
  rw [Int.ofNat_zero, Int.add_zero] at free
  refine ⟨_,free,?_,?_⟩
  · have start : Reverse.Reach r.b (-A) ((r.b-1)*h+(A.natAbs+2)) 0
        (deficit (enter (r.b^h) u)) := by
      apply Reverse.Reach.start
      have bound := E.bound
      simp only [deficit,enter] at *
      omega
    have low := (deficit_lt_iff.mp (start.bound limit)).1
    rw [tailDepth,zero]
    apply close_of_small hb
    change -(smallWidth r.b h : Int) ≤ (enter (r.b^h) u).depth
    unfold smallWidth
    omega
  · rw [tailDepth,zero]
    rfl

/-- A free terminal block would have to reach its own width, which
contradicts the reset-free upper bound. -/
theorem FirstEntry.zero_mark (E : FirstEntry r.b e h Y x 0 A t u)
    (edge : BridgeBoundary r.b e d0 h Y A)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (kit : Launch.Kit r.b h I M A (RowLabel r (fun _ => True))) :
    ∃ s, BlockMark r.b e h Y x A 0 s := by
  by_cases exists_mark : ∃ s, BlockMark r.b e h Y x A 0 s
  · exact exists_mark
  obtain ⟨X,free,initial,_⟩ := E.zero_free edge kit.base phase kit.wait
    (fun s mark => exists_mark ⟨s,mark⟩)
  have cell : Launch.Cell r.b h h h 0 0 :=
    ⟨Nat.dvd_zero _,.inl ⟨rfl,rfl⟩,Nat.le_refl _⟩
  have boost : Launch.Boost r.b A (Matched.coefficient r.b A 0 0) := by
    unfold Launch.Boost Matched.coefficient
    omega
  obtain ⟨j,le,hit⟩ := kit.land cell free boost (Nat.le_refl 0) (by omega) (.inl initial)
  rw [Nat.zero_add,Nat.zero_add] at hit
  exact False.elim (Int.not_le.mpr (free.top j (Nat.zero_le _) le) hit)

theorem FirstEntry.zero_fresh (E : FirstEntry r.b e h Y x 0 A t u)
    (edge : BridgeBoundary r.b e d0 h Y A)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (kit : Launch.Kit r.b h I M A (RowLabel r (fun _ => True)))
    (right : r.b^h ≤ u+1+square h) : FreshMark r.b e h Y x A := by
  obtain ⟨_,mark⟩ := E.zero_mark edge phase kit
  exact E.fresh_of_right right mark

end Classification.General.FiniteEntrance
