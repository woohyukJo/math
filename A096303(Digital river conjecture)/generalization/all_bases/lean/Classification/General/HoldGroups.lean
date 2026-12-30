import Classification.General.GroupData
import Classification.General.ReverseChart

/-! The normalized group before a signed hold (EntranceChain §3).
The initial exponent is the one supplied by RowPair.both. The clock
advance across the preceding block must be P, so that its contribution
disappears modulo the number of groups. -/
namespace Classification.General

namespace Chart

theorem count_constant {b P H i n : Nat} {A : Int} {s : State} (hi : i ≤ n)
    (absent : ∀ k, i ≤ k → k < n → ¬ Holds b P H A (run b P H A s k)) :
    holdCount b P H A s n = holdCount b P H A s i := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hi
  clear hi
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, holdCount, if_neg (absent (i+k) (by omega) (by omega)), Nat.add_zero]
    exact ih (fun t l r => absent t l (by omega))

theorem count_last {b P H i n : Nat} {A : Int} {s : State} (hi : i < n)
    (hit : Holds b P H A (run b P H A s i))
    (absent : ∀ k, i+1 ≤ k → k < n → ¬ Holds b P H A (run b P H A s k)) :
    holdCount b P H A s n = holdCount b P H A s i + 1 := by
  rw [count_constant hi absent, holdCount, if_pos hit]

end Chart

namespace FiniteEntrance

def stateAt (b h : Nat) (A : Int) (j u i : Nat) : Chart.State :=
  Chart.run b (b^h) ((b-1)*h) (A+j) (Chart.enter (b^h) u) i

def countAt (b h : Nat) (A : Int) (j u i : Nat) : Nat :=
  Chart.holdCount b (b^h) ((b-1)*h) (A+j) (Chart.enter (b^h) u) i

def preGroup (r : Obstruction.Row) (h k : Nat) (A : Int) (j t u i : Nat) : Nat :=
  (k+(t+1)+countAt r.b h A j u i) % r.groups

/-- The numerical label used in a path proof can be appended independently
of this group tag. Absolute time is always measured on the original path. -/
def GroupAt (r : Obstruction.Row) (e h Y x k : Nat) (A : Int) (j time g : Nat) : Prop :=
  ∃ t u i, FirstEntry r.b e h Y x j A t u ∧
    time = t+1+i ∧ g = preGroup r h k A j t u i

variable {r : Obstruction.Row} {e h d0 Y x k j t u time g i n : Nat} {A : Int}

theorem FirstEntry.groupAt_iff (E : FirstEntry r.b e h Y x j A t u) :
    GroupAt r e h Y x k A j (t+1+i) g ↔ g = preGroup r h k A j t u i := by
  constructor
  · rintro ⟨t', u', i', F, ht, hg⟩
    obtain ⟨rfl, rfl⟩ := E.unique F
    rwa [show i = i' by omega]
  exact fun hg => ⟨t, u, i, E, rfl, hg⟩

theorem BlockMark.group (mark : BlockMark r.b e h Y x A j time) (k : Nat) :
    ∃ g, GroupAt r e h Y x k A j time g := by
  obtain ⟨_, t, u, _, E, _, i, _, ht, _⟩ := mark
  exact ⟨_, t, u, i, E, ht, rfl⟩

theorem GroupAt.unique (tag : GroupAt r e h Y x k A j time g)
    {g' : Nat} (other : GroupAt r e h Y x k A j time g') : g = g' := by
  obtain ⟨t, u, i, E, rfl, rfl⟩ := tag
  exact (E.groupAt_iff.mp other).symm

theorem GroupAt.lt (tag : GroupAt r e h Y x k A j time g) (hr : r ∈ Obstruction.rows) :
    g < r.groups := by
  obtain ⟨_, _, _, _, _, rfl⟩ := tag
  exact Nat.mod_lt _ (Obstruction.row_groups hr).1

/-- Use the signed stable lift at the initial point, double once for
each step up to entry, and thereafter once for each earlier hold. -/
theorem FirstEntry.normal_at (E : FirstEntry r.b e h Y x j A t u)
    (edge : BridgeBoundary r.b e d0 h Y A) (hb : 3 ≤ r.b) (hj : j < r.b)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0) (i : Nat) :
    Chart.Normal r.b (A+j) (stateAt r.b h A j u i)
      ↑(2^(k+(t+1)+countAt r.b h A j u i)*r.x : Nat) := by
  obtain ⟨_, S, rule⟩ := edge.chart hb hj
  have sign : (↑(2^(k+(t+1))*r.x : Nat) : Int) % ↑(r.b-1) =
      (-↑(2^(t+1)*(x+e) : Nat) : Int) % ↑(r.b-1) := by
    have hd := Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero phase) (2^(t+1))
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (t+1) k] at hd
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [show (↑(2^(k+(t+1))*r.x : Nat) : Int) - -↑(2^(t+1)*(x+e) : Nat) =
          ↑(2^(k+(t+1))*r.x + 2^(t+1)*(x+e) : Nat) by omega]
    exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd.mpr hd)
  have start := (S.normal_entry rule E.hit).congr sign.symm
  rw [Nat.add_comm (k+(t+1)), Nat.pow_add 2 _ (k+(t+1)), Nat.mul_assoc,
      Int.ofNat_mul, Int.natCast_pow, Int.ofNat_two]
  exact S.run_normal start i

theorem FirstEntry.group_at (E : FirstEntry r.b e h Y x j A t u)
    (edge : BridgeBoundary r.b e d0 h Y A) (hb : 3 ≤ r.b) (hj : j < r.b)
    (hr : r ∈ Obstruction.rows) (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0) (i : Nat) :
    Obstruction.HasGroup r (A+j) (stateAt r.b h A j u i) (preGroup r h k A j t u i) :=
  Obstruction.hasGroup_of_normal hr (E.normal_at edge hb hj phase i)

/-- At an actual mark the tag is the normalized group of the input,
with a representative strictly smaller than the checked period. -/
theorem GroupAt.realized (tag : GroupAt r e h Y x k A j time g)
    (edge : BridgeBoundary r.b e d0 h Y A) (hb : 3 ≤ r.b) (hr : r ∈ Obstruction.rows)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0) (mark : BlockMark r.b e h Y x A j time) :
    ∃ t u i, FirstEntry r.b e h Y x j A t u ∧ time = t+1+i ∧
      let s := stateAt r.b h A j u i
      term r.b e x time = blockStart (r.b^h) Y j + Chart.position (r.b^h) s ∧
      Chart.Valid (r.b^h) s ∧ Chart.Holds r.b (r.b^h) ((r.b-1)*h) (A+j) s ∧
      Obstruction.HasGroup r (A+j) s g := by
  obtain ⟨hj, t, u, n, E, tr, i, hi, rfl, hh⟩ := mark
  rw [E.groupAt_iff.mp tag]
  exact ⟨t, u, i, E, rfl, tr.actual i (Nat.le_of_lt hi), tr.valid i hi, hh,
    E.group_at edge hb hj hr phase i⟩

theorem FirstEntry.count_after_last {b : Nat} (E : FirstEntry b e h Y x j A t u)
    (hj : j < b)
    (tr : Chart.Trace b e (b^h) ((b-1)*h) (blockStart (b^h) Y j) x (t+1) n
      (A+j) (Chart.enter (b^h) u)) (hi : i < n)
    (last : LastMarked (BlockMark b e h Y x A) j (t+1+i)) :
    countAt b h A j u n = countAt b h A j u i + 1 :=
  Chart.count_last hi ((E.mark_iff hj tr hi).mp last.1) (E.after_last hj tr last)

theorem FirstEntry.count_before_unique {b : Nat} (E : FirstEntry b e h Y x j A t u)
    (hj : j < b)
    (tr : Chart.Trace b e (b^h) ((b-1)*h) (blockStart (b^h) Y j) x (t+1) n
      (A+j) (Chart.enter (b^h) u)) (hi : i < n)
    (unique : ∀ s, BlockMark b e h Y x A j s → s = t+1+i) :
    countAt b h A j u i = 0 := by
  unfold countAt
  apply Chart.count_constant (Nat.zero_le i)
  intro l _ hl hh
  have := unique _ ((E.mark_iff hj tr (Nat.lt_trans hl hi)).mpr hh)
  omega

/-- A unique hold in j is preceded by exactly the entry group. -/
theorem GroupAt.of_unique (tag : GroupAt r e h Y x k A j time g)
    (E : FirstEntry r.b e h Y x j A t u) (mark : BlockMark r.b e h Y x A j time)
    (unique : ∀ s, BlockMark r.b e h Y x A j s → s = time) :
    g = (k+(t+1)) % r.groups := by
  obtain ⟨hj, t', u', n, F, tr, i, hi, rfl, _⟩ := mark
  obtain ⟨rfl, rfl⟩ := E.unique F
  rw [E.groupAt_iff.mp tag, preGroup, E.count_before_unique hj tr hi unique, Nat.add_zero]

variable {t' u' B s g' : Nat}

/-- Every marked time in the preceding block must occur before the end
of its complete trace. Its last mark accounts for the final unit of the
total count, even when the original mark witness used a shorter trace. -/
theorem GroupAt.of_last (tag : GroupAt r e h Y x k A (j+1) time g)
    (E : FirstEntry r.b e h Y x (j+1) A t u)
    (tr : BlockTrace r.b e h Y x j t u t' u' B A)
    (last : LastMarked (BlockMark r.b e h Y x A) (j+1) time) :
    ∃ i < t'-t, time = t+1+i ∧ g = preGroup r h k A (j+1) t u i ∧
      countAt r.b h A (j+1) u (t'-t) = countAt r.b h A (j+1) u i + 1 := by
  obtain ⟨hj, t0, u0, n0, E0, tr0, i, hi, rfl, _⟩ := last.1
  obtain ⟨rfl, rfl⟩ := E.unique E0
  have inside : i < t'-t := by
    by_cases done : i < t'-t
    · exact done
    have bad := (tr0.valid (t'-t) (by omega)).in_block
    rw [tr.exit] at bad
    omega
  exact ⟨i, inside, rfl, E.groupAt_iff.mp tag, E.count_after_last hj tr.trace inside last⟩

/-- Consecutive obstructions read in physical order, from block j+1 to j.
The previous hold is last. The following hold is unique. -/
theorem GroupAt.next (previous : GroupAt r e h Y x k A (j+1) time g)
    (current : GroupAt r e h Y x k A j s g') (hr : r ∈ Obstruction.rows) (hh : 8 ≤ h)
    (E : FirstEntry r.b e h Y x (j+1) A t u) (F : FirstEntry r.b e h Y x j A t' u')
    (tr : BlockTrace r.b e h Y x j t u t' u' B A)
    (clock : (stateAt r.b h A (j+1) u (t'-t)).clock = r.b^h)
    (last : LastMarked (BlockMark r.b e h Y x A) (j+1) time)
    (mark : BlockMark r.b e h Y x A j s)
    (unique : ∀ v, BlockMark r.b e h Y x A j v → v = s) :
    Obstruction.nextGroup r.table g = g' := by
  obtain ⟨i, _, _, hg, count⟩ := previous.of_last E tr last
  have hg' := current.of_unique F mark unique
  have ticks : (stateAt r.b h A (j+1) u (t'-t)).clock +
      countAt r.b h A (j+1) u (t'-t) = t'-t := by
    simpa only [Chart.enter, Nat.zero_add] using
      Chart.run_clock r.b (r.b^h) ((r.b-1)*h) (A+↑(j+1)) (Chart.enter (r.b^h) u) (t'-t)
  have ht := tr.earlier
  have split : k+(t'+1) = (k+(t+1)+countAt r.b h A (j+1) u i+1) + r.b^h := by omega
  rw [hg, hg', preGroup]
  change ((k+(t+1)+countAt r.b h A (j+1) u i) % r.groups + 1) % r.groups = _
  rw [Nat.mod_add_mod, split, ← Nat.add_mod_mod _ (r.b^h),
      Nat.mod_eq_zero_of_dvd (Obstruction.groups_dvd_width hr hh), Nat.add_zero]

/-- If the incoming offset is at least B, the alternative exit at
clock P-1 is impossible. No extra phase estimate is needed. -/
theorem GroupAt.next_of_large (previous : GroupAt r e h Y x k A (j+1) time g)
    (current : GroupAt r e h Y x k A j s g') (hr : r ∈ Obstruction.rows) (hh : 8 ≤ h)
    (edge : BridgeBoundary r.b e d0 h Y A) (hb : 3 ≤ r.b) (hj : j+2 ≤ r.b)
    (E : FirstEntry r.b e h Y x (j+1) A t u) (F : FirstEntry r.b e h Y x j A t' u')
    (tr : BlockTrace r.b e h Y x j t u t' u' B A) (room : B ≤ r.b^h) (large : B ≤ u')
    (last : LastMarked (BlockMark r.b e h Y x A) (j+1) time)
    (mark : BlockMark r.b e h Y x A j s)
    (unique : ∀ v, BlockMark r.b e h Y x A j v → v = s) :
    Obstruction.nextGroup r.table g = g' := by
  rcases tr.exit_cases edge hb hj room with ⟨clock, _⟩ | ⟨_, _, small⟩
  · exact previous.next current hr hh E F tr clock last mark unique
  omega

theorem GroupAt.entry (tag : GroupAt r e h Y x k A j time g) :
    ∃ t u, FirstEntry r.b e h Y x j A t u := by
  obtain ⟨t, u, _, E, _⟩ := tag
  exact ⟨t, u, E⟩

/-- When small arrivals are accepted, a missed entrance forces a full
clock crossing. The entries themselves are carried by the two tags. -/
theorem GroupAt.next_of_miss (previous : GroupAt r e h Y x k A (j+1) time g)
    (current : GroupAt r e h Y x k A j s g') (hr : r ∈ Obstruction.rows) (hh : 8 ≤ h)
    (edge : BridgeBoundary r.b e d0 h Y A) (hb : 3 ≤ r.b) (hj : j+2 ≤ r.b)
    (limit : Reverse.Bounded r.b (-A) ((r.b-1)*h+A.natAbs) B) (room : B ≤ r.b^h)
    {accept : Nat → Nat → Prop}
    (small : ∀ t u, FirstEntry r.b e h Y x j A t u → u < B →
      accept j (blockStart (r.b^h) Y j + u))
    (miss : ¬ Accepted r.b e (r.b^h) Y x accept j)
    (last : LastMarked (BlockMark r.b e h Y x A) (j+1) time)
    (mark : BlockMark r.b e h Y x A j s)
    (unique : ∀ v, BlockMark r.b e h Y x A j v → v = s) :
    Obstruction.nextGroup r.table g = g' := by
  obtain ⟨t, u, E⟩ := previous.entry
  obtain ⟨t', u', F⟩ := current.entry
  have large : B ≤ u' := Nat.le_of_not_gt (fun h => miss (F.accepted (small t' u' F h)))
  exact previous.next_of_large current hr hh edge hb hj E F
    (edge.block_trace hb hj E F limit room) room large last mark unique

def GroupTag (r : Obstruction.Row) (e h Y x k : Nat) (A : Int)
    (label : Nat → Nat → Nat → Nat → Prop) (j t i a : Nat) : Prop :=
  GroupAt r e h Y x k A j t i ∧ label j t i a

/-- Use the computed group in the physical obstruction reduction.
After proving uniqueness at a surviving entry, the numerical label test
may assume the two pre-hold groups are consecutive. -/
theorem PhysicalPath.of_group_estimates {T W : Nat}
    (hr : r ∈ Obstruction.rows) (hb : 3 ≤ r.b) (hx : Permitted e x)
    (edge : BridgeBoundary r.b e d0 h Y A) (hh : 8 ≤ h)
    (limit : Reverse.Bounded r.b (-A) ((r.b-1)*h+A.natAbs) B) (room : B ≤ r.b^h)
    (k : Nat) (accept : Nat → Nat → Prop) (label : Nat → Nat → Nat → Nat → Prop)
    (small : ∀ j, 2 ≤ j → j < r.J → ∀ t u, FirstEntry r.b e h Y x j A t u → u < B →
      accept j (blockStart (r.b^h) Y j + u))
    (force : ∀ j, 2 ≤ j → j ≤ r.J → ¬ Accepted r.b e (r.b^h) Y x accept (j-1) →
      ∃ t, BlockMark r.b e h Y x A j t)
    (identify : ∀ j t i, 2 ≤ j → j ≤ r.J → ¬ Accepted r.b e (r.b^h) Y x accept (j-1) →
      LastMarked (BlockMark r.b e h Y x A) j t → GroupAt r e h Y x k A j t i →
      ∃ a, label j t i a ∧ a ∈ Obstruction.labels r.table j i)
    (transfer : ∀ j t i a, 2 ≤ j → j < r.J → ¬ Accepted r.b e (r.b^h) Y x accept (j-1) →
      LastMarked (BlockMark r.b e h Y x A) j t → GroupAt r e h Y x k A j t i → label j t i a →
      a ∈ Obstruction.entries (Obstruction.column r.table j) i →
      ¬ Accepted r.b e (r.b^h) Y x accept j ∧
        (∀ v, BlockMark r.b e h Y x A j v → v = t) ∧
        ∀ s g u, LastMarked (BlockMark r.b e h Y x A) (j+1) s →
          GroupAt r e h Y x k A (j+1) s g → label (j+1) s g u →
          Obstruction.nextGroup r.table g = i → u ≤ a+1)
    (capture : Accepted r.b e (r.b^h) Y x accept 1 → EarlyHit r.b e (r.b^h) Y T W x) :
    PhysicalPath r e (r.b^h) Y x T W := by
  refine PhysicalPath.of_estimates (by omega) hx (BlockMark r.b e h Y x A)
    (blockMark_raw edge hb) accept (GroupTag r e h Y x k A label) force ?_ ?_ capture
  · intro j t hj hj' miss last
    obtain ⟨i, tag⟩ := BlockMark.group (r := r) last.1 k
    obtain ⟨a, lab, mem⟩ := identify j t i hj hj' miss last tag
    exact ⟨i, a, ⟨tag, lab⟩, mem⟩
  · rintro j t i a hj hj' miss last ⟨tag, lab⟩ mem
    obtain ⟨bad, unique, numeric⟩ := transfer j t i a hj hj' miss last tag lab mem
    refine ⟨bad, ?_⟩
    rintro s g u earlier ⟨prev, sym⟩
    have space := row_preceding hr
    have next := prev.next_of_miss tag hr hh edge hb (by omega) limit room
      (small j hj hj') bad earlier last.1 unique
    exact ⟨next, numeric s g u earlier prev sym next⟩

end FiniteEntrance
end Classification.General
