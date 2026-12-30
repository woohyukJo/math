import Classification.General.SiteTiming

/-! Apply a site delay to the final nonnegative portion before a signed
hold. This rules out an earlier hold, an earlier negative input, and
the whole permitted right entrance interval at a surviving site. -/
namespace Classification.General.SiteTiming

open FiniteEntrance

variable {r : Obstruction.Row} {D : Requests.Data}
    {e h d0 Y x k j stamp i t u n l error : Nat} {a : Int}

def height (r : Obstruction.Row) (D : Requests.Data) (j i : Nat) (a : Int)
    (h error : Nat) := launch r D j i a * r.b^(h-1)+error

/-- The normalized group used by the test is the group before the
hold. The output clock of the exact hit is one later than the hold's
input clock, independent of the physical reset. -/
theorem delay_of_fresh (delay : AtSite r D j i a h error)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hb : 3 ≤ r.b)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (E : FirstEntry r.b e h Y x j D.C t u) (hj : j < r.b)
    (tr : Chart.Trace r.b e (r.b^h) ((r.b-1)*h) (blockStart (r.b^h) Y j) x
      (t+1) n (D.C+j) (Chart.enter (r.b^h) u)) (hl : l < n)
    (hold : Chart.Holds r.b (r.b^h) ((r.b-1)*h) (D.C+j) (stateAt r.b h D.C j u l))
    (tag : GroupAt r e h Y x k D.C j (t+1+l) i)
    (room : (r.b-1)*h+(D.C+j).natAbs ≤ error)
    (fresh : Chart.Fresh r.b (r.b^h) ((r.b-1)*h) (height r D j i a h error)
      (D.C+j) (Chart.enter (r.b^h) u) l) :
    time r D j i * r.b^(h-1)+error < (stateAt r.b h D.C j u l).clock+1 := by
  obtain ⟨_, S, _⟩ := edge.chart hb hj
  have nonneg := (S.reset (tr.valid l hl).upper hold).1
  obtain ⟨s, tail⟩ := tr.positive_tail S hl nonneg
  have first := tail.first_hit tr hl hold
  have atStart := E.normal_at edge hb hj phase s
  have same : countAt r.b h D.C j u l = countAt r.b h D.C j u s :=
    Chart.count_constant tail.le tail.plain
  have group := E.groupAt_iff.mp tag
  rw [preGroup, same] at group
  let exp := k+(t+1)+countAt r.b h D.C j u s
  have ok : Matched.Group r i ↑(2^exp*r.x : Nat) := ⟨exp, group.symm, rfl⟩
  refine delay first ?_ ok (first.portion.phase (by omega) ?_)
  · rw [tail.input (Nat.le_refl _) tail.le]
    exact tail.small (Nat.le_trans room (Nat.le_add_left _ _)) fresh
  rw [tail.input (Nat.le_refl _) tail.le, Int.toNat_of_nonneg (tail.above s (Nat.le_refl _) tail.le)]
  exact atStart

/-- The latest possible obstruction clock from EntranceChain (4). -/
def OnTime (r : Obstruction.Row) (D : Requests.Data) (e h Y x j stamp i : Nat) : Prop :=
  ∀ t u, FirstEntry r.b e h Y x j D.C t u →
    (stateAt r.b h D.C j u (stamp-(t+1))).clock ≤ time r D j i*r.b^(h-1)+h^3

/-- Information forced by the timing test, stated in actual block
coordinates. The mark is unique and the incoming group equals its group. -/
structure Consequence (r : Obstruction.Row) (D : Requests.Data) (e h Y x k j stamp i : Nat)
    (a : Int) : Prop where
  unique : ∀ v, BlockMark r.b e h Y x D.C j v → v = stamp
  entrance : ∀ t u, FirstEntry r.b e h Y x j D.C t u →
    i = (k+(t+1)) % r.groups ∧
    u+1+height r D j i a h (h^3+1) < r.b^h ∧
    (stateAt r.b h D.C j u (stamp-(t+1))).clock = stamp-(t+1) ∧
    ∀ l < stamp-(t+1), 0 ≤ (stateAt r.b h D.C j u l).depth

theorem timing_consequence (delay : AtSite r D j i a h (h^3+1))
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hb : 3 ≤ r.b)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (last : LastMarked (BlockMark r.b e h Y x D.C) j stamp)
    (tag : GroupAt r e h Y x k D.C j stamp i) (onTime : OnTime r D e h Y x j stamp i)
    (room : (r.b-1)*h+(D.C+j).natAbs ≤ h^3+1) :
    Consequence r D e h Y x k j stamp i a := by
  obtain ⟨hj, t, u, n, E, tr, l, hl, rfl, hold⟩ := last.1
  have notFresh : ¬ Chart.Fresh r.b (r.b^h) ((r.b-1)*h) (height r D j i a h (h^3+1))
      (D.C+j) (Chart.enter (r.b^h) u) l := by
    intro fresh
    have tooLate := delay_of_fresh delay edge hb phase E hj tr hl hold tag room fresh
    have upper := onTime t u E
    rw [Nat.add_sub_cancel_left] at upper
    omega
  have unique (v : Nat) (prev : BlockMark r.b e h Y x D.C j v) : v = t+1+l := by
    have le := last.2 v prev
    obtain ⟨_, t', u', _, F, _, l', _, ht, hold'⟩ := prev
    obtain ⟨rfl, rfl⟩ := E.unique F
    by_cases eq : v = t+1+l
    · exact eq
    exact False.elim (notFresh (.inr ⟨l', by omega, .inl hold'⟩))
  refine ⟨unique, ?_⟩
  intro t' u' F
  obtain ⟨rfl, rfl⟩ := E.unique F
  rw [Nat.add_sub_cancel_left]
  refine ⟨tag.of_unique E last.1 unique, ?_, ?_, ?_⟩
  · have far : ¬ (Chart.enter (r.b^h) u).depth ≤ ↑(height r D j i a h (h^3+1)) :=
      fun h => notFresh (.inl h)
    simp only [Chart.enter] at far
    omega
  · have count := E.count_before_unique hj tr hl unique
    have ticks := Chart.run_clock r.b (r.b^h) ((r.b-1)*h) (D.C+j) (Chart.enter (r.b^h) u) l
    unfold countAt at count
    rw [count, Nat.add_zero] at ticks
    simpa only [stateAt, Chart.enter, Nat.zero_add] using ticks
  · intro v hv
    exact Int.le_of_not_gt fun neg => notFresh (.inr ⟨v, hv, .inr neg⟩)

theorem reset_room (hb : 3 ≤ r.b) (hj : j < r.b) (hh : D.C.natAbs+r.b ≤ h) :
    (r.b-1)*h+(D.C+j).natAbs ≤ h^3+1 := by
  have coeff := Int.natAbs_add_le D.C (j : Int)
  change (D.C+j).natAbs ≤ D.C.natAbs+j at coeff
  have linear := Nat.mul_le_mul_right h (by omega : r.b-1+1 ≤ h)
  rw [Nat.succ_mul] at linear
  have cube := Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 2 ≤ 3)
  rw [Nat.pow_two] at cube
  omega

variable {unit : Nat → Nat → Int}

theorem Delays.consequence (delays : Delays r D unit h (h^3+1))
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hr : r ∈ Obstruction.rows)
    (large : D.C.natAbs+r.b ≤ h) (hj : 1 ≤ j) (req : Requests.Required r j i)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (last : LastMarked (BlockMark r.b e h Y x D.C) j stamp)
    (tag : GroupAt r e h Y x k D.C j stamp i) (onTime : OnTime r D e h Y x j stamp i) :
    Consequence r D e h Y x k j stamp i (unit j i) := by
  have := (Obstruction.row_radix hr).1
  have hb : 3 ≤ r.b := by omega
  have := row_preceding hr
  have := req.1
  exact timing_consequence (delays j i hj req) edge hb phase last tag onTime
    (reset_room hb (by omega : j < r.b) large)

end Classification.General.SiteTiming

namespace Classification.General.FiniteEntrance

open SiteTiming

/-- The timing part of the path argument. The passage estimates still
supply a mark in the window and the numerical label comparison. On
surviving sites, uniqueness, the incoming group and the exclusion of
right entrances are consequences of the tested line bounds. -/
theorem PhysicalPath.of_site_estimates {r : Obstruction.Row} {D : Requests.Data}
    {e h d0 Y x k B T W : Nat} {unit : Nat → Nat → Int}
    (hr : r ∈ Obstruction.rows) (hx : Permitted e x)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (large : D.C.natAbs+r.b ≤ h)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (delays : Delays r D unit h (h^3+1))
    (limit : Reverse.Bounded r.b (-D.C) ((r.b-1)*h+D.C.natAbs) B) (room : B ≤ r.b^h)
    (accept : Nat → Nat → Prop) (label : Nat → Nat → Nat → Nat → Prop)
    (small : ∀ j, 2 ≤ j → j < r.J → ∀ t u, FirstEntry r.b e h Y x j D.C t u → u < B →
      accept j (blockStart (r.b^h) Y j + u))
    (force : ∀ j, 2 ≤ j → j ≤ r.J → ¬ Accepted r.b e (r.b^h) Y x accept (j-1) →
      ∃ t, BlockMark r.b e h Y x D.C j t)
    (identify : ∀ j t i, 2 ≤ j → j ≤ r.J → ¬ Accepted r.b e (r.b^h) Y x accept (j-1) →
      LastMarked (BlockMark r.b e h Y x D.C) j t → GroupAt r e h Y x k D.C j t i →
      ∃ a, label j t i a ∧ a ∈ Obstruction.labels r.table j i)
    (transfer : ∀ j t i a, 2 ≤ j → j < r.J → ¬ Accepted r.b e (r.b^h) Y x accept (j-1) →
      LastMarked (BlockMark r.b e h Y x D.C) j t → GroupAt r e h Y x k D.C j t i →
      label j t i a → a ∈ Obstruction.entries (Obstruction.column r.table j) i →
      OnTime r D e h Y x j t i ∧ (Consequence r D e h Y x k j t i (unit j i) →
        ¬ Accepted r.b e (r.b^h) Y x accept j ∧
        ∀ s g u, LastMarked (BlockMark r.b e h Y x D.C) (j+1) s →
          GroupAt r e h Y x k D.C (j+1) s g → label (j+1) s g u →
          Obstruction.nextGroup r.table g = i → u ≤ a+1))
    (capture : Accepted r.b e (r.b^h) Y x accept 1 → EarlyHit r.b e (r.b^h) Y T W x) :
    PhysicalPath r e (r.b^h) Y x T W := by
  have := (Obstruction.row_radix hr).1
  refine PhysicalPath.of_group_estimates hr (by omega) hx edge (by omega) limit room k
    accept label small force identify ?_ capture
  intro j t i a hj hj' miss last tag lab survives
  obtain ⟨time, use⟩ := transfer j t i a hj hj' miss last tag lab survives
  have req := Requests.Required.survivor hr hj hj' (i := i) (a := a) survives
  have tests := delays.consequence edge hr large (by omega) req phase last tag time
  obtain ⟨bad, numeric⟩ := use tests
  exact ⟨bad, tests.unique, numeric⟩

end Classification.General.FiniteEntrance
