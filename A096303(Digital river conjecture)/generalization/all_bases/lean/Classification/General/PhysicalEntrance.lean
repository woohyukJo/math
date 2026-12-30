import Classification.General.LastMark
import Classification.General.SelectedEntrance

/-!
Apply the common obstruction argument in physical coordinates. The
remaining inputs concern the early exits and the interpretation of the
surviving speed labels. All time, post-hold and chart estimates are
derived from the same peak and slope data.
-/
namespace Classification.General.Physical

open FiniteEntrance SiteTiming GroupTiming LinePortion Matched

/-- The incoming group determines the two widths. A local exit test
decides which groups can still give a bad arrival. -/
structure Data (r : Obstruction.Row) (D : Requests.Data) where
  unit : Nat → Int
  speed : Nat → Nat
  left : Nat → Nat → Nat
  bad : Nat → Nat → Prop

variable {r : Obstruction.Row} {D : Requests.Data} {e h d0 Y x k j t u i s a N : Nat}

def beta (j : Nat) := if j = 2 then 1 else j

/-- Keep a number only if the pre-hold test really uses it. -/
def Data.label (F : Data r D) (j i : Nat) : Nat :=
  if later D j then F.speed i else r.b

structure Prices (F : Data r D) : Prop extends Bounds r D F.unit where
  speed_ok : ∀ i < r.groups, ∀ c, Realizes r.b c 1 (Group r i) → (F.speed i : Int) ≤ c
  survive : ∀ j i, 2 ≤ j → j ≤ r.J → i < r.groups → F.bad j i →
    F.label j i ∈ Obstruction.labels r.table j i
  adjacent : ∀ j i g, 2 ≤ j → j < r.J → i < r.groups → g < r.groups →
    F.bad j i → F.bad (j+1) g → Obstruction.nextGroup r.table g = i →
    F.label (j+1) g ≤ F.label j i + 1

variable {F : Data r D}

theorem Prices.gate (P : Prices F) (hi : i < r.groups)
    (mem : F.label j i ∈ Requests.live r j i) : Eligible r D j i := by
  apply eligible_of_label mem
  intro late c line
  rw [Data.label, if_pos late]
  exact P.speed_ok _ hi c line

def arrival (r : Obstruction.Row) (k t : Nat) := (k+(t+1)) % r.groups

def Data.leftSide (F : Data r D) (h k j t u : Nat) : Prop :=
  2*u ≤ 2*F.left j (arrival r k t)*r.b^(h-1) + 3*((r.b-1)*h)

def Data.rightSide (F : Data r D) (h k N j t u : Nat) : Prop :=
  let g := arrival r k t
  r.b^h ≤ u + 1 + height r D j g (F.unit g) h (N*h)

/-- The group is read at the actual first crossing, so it is defined
before any information about the number of later holds is used. -/
def Data.accept (F : Data r D) (e h Y x k N j p : Nat) : Prop :=
  ∃ t u, FirstEntry r.b e h Y x j D.C t u ∧ p = blockStart (r.b^h) Y j+u ∧
    (F.leftSide h k j t u ∨ F.rightSide h k N j t u)

abbrev Entry (F : Data r D) (e h Y x k N j : Nat) :=
  Accepted r.b e (r.b^h) Y x (F.accept e h Y x k N) j

theorem accept_iff (E : FirstEntry r.b e h Y x j D.C t u) :
    Entry F e h Y x k N j ↔ F.leftSide h k j t u ∨ F.rightSide h k N j t u := by
  rw [Entry, E.accepted_iff]
  constructor
  · rintro ⟨v,w,first,_,ok⟩
    obtain ⟨rfl,rfl⟩ := E.unique first
    exact ok
  exact fun ok => ⟨t,u,E,rfl,ok⟩

/-- The lower end of the obstruction window. -/
def AfterCut (r : Obstruction.Row) (D : Requests.Data) (e h Y x j s : Nat) :=
  ∀ t u, FirstEntry r.b e h Y x j D.C t u →
    beta j*r.b^(h-1) < (stateAt r.b h D.C j u (s-(t+1))).clock

def smallWidth (b h : Nat) := (b-1)*h+h

theorem accept_small (hb : 3 ≤ r.b) (E : FirstEntry r.b e h Y x j D.C t u)
    (edge : u < smallWidth r.b h ∨ r.b^h ≤ u+1+N*h) :
    F.accept e h Y x k N j (blockStart (r.b^h) Y j + u) := by
  refine ⟨t,u,E,rfl,?_⟩
  rcases edge with left|right
  · left
    have := Nat.mul_le_mul_right h (by omega : 2 ≤ r.b-1)
    unfold Data.leftSide
    unfold smallWidth at left
    omega
  · right
    unfold Data.rightSide height
    omega

theorem AfterCut.mono {s' : Nat} (cut : AfterCut r D e h Y x j s)
    (le : s ≤ s') : AfterCut r D e h Y x j s' :=
  fun t _ E => Nat.lt_of_lt_of_le (cut _ _ E)
    (Chart.run_clock_mono _ _ _ _ _ (Nat.sub_le_sub_right le (t+1)))

/-- Four local passage estimates. The no-hold implication and the
test on each remaining last mark need only be verified at the chosen
placement. No quantitative line comparison is assumed here. -/
structure Exits (F : Data r D) (e h Y x k N : Nat) : Prop where
  reach : ∀ j, 2 ≤ j → j ≤ r.J → ¬ Entry F e h Y x k N (j-1) →
    ∃ s, BlockMark r.b e h Y x D.C j s ∧ AfterCut r D e h Y x j s
  filter : ∀ j s i, 2 ≤ j → j ≤ r.J → ¬ Entry F e h Y x k N (j-1) →
    LastMarked (BlockMark r.b e h Y x D.C) j s →
    GroupAt r e h Y x k D.C j s i → AfterCut r D e h Y x j s →
    OnTime r D e h Y x j s i → F.bad j i
  left : ∀ j, 2 ≤ j → j < r.J → ∀ t u, FirstEntry r.b e h Y x j D.C t u →
    F.leftSide h k j t u →
    ∃ s, BlockMark r.b e h Y x D.C j s ∧ ¬ AfterCut r D e h Y x j s
  finalBlock : Entry F e h Y x k N 1 → FreshMark r.b e h Y x D.C

theorem Exits.after (out : Exits F e h Y x k N)
    (hj : 2 ≤ j) (hj' : j ≤ r.J) (miss : ¬ Entry F e h Y x k N (j-1))
    (last : LastMarked (BlockMark r.b e h Y x D.C) j s) :
    AfterCut r D e h Y x j s := by
  obtain ⟨t,hold,past⟩ := out.reach _ hj hj' miss
  exact past.mono (last.2 _ hold)

theorem Exits.rejected (out : Exits F e h Y x k N) (large : N ≤ h)
    (hj : 2 ≤ j) (hj' : j < r.J) (miss : ¬ Entry F e h Y x k N (j-1))
    (last : LastMarked (BlockMark r.b e h Y x D.C) j s)
    (tag : GroupAt r e h Y x k D.C j s i)
    (test : Consequence r D e h Y x k j s i (F.unit i)) :
    ¬ Entry F e h Y x k N j := by
  intro good
  obtain ⟨t,u,E⟩ := tag.entry
  obtain ⟨incoming,far,_⟩ := test.entrance t u E
  rcases (accept_iff E).mp good with early | right
  · obtain ⟨v,mark,notLate⟩ := out.left _ hj hj' t u E early
    rw [test.unique v mark] at notLate
    exact notLate (out.after hj (Nat.le_of_lt hj') miss last)
  · change r.b^h ≤ u + 1 + height r D j (arrival r k t)
      (F.unit (arrival r k t)) h (N*h) at right
    change i = arrival r k t at incoming
    rw [← incoming] at right
    have cmp : N*h ≤ h^3 := Nat.le_trans (Nat.mul_le_mul_right h large)
      (by
        by_cases eq : h = 0
        · simp [eq]
        rw [← Nat.pow_two]
        exact Nat.pow_le_pow_right (by omega) (by decide))
    unfold height at right far
    omega

/-- Timing and final capture data independent of the chosen path. -/
structure Uniform (F : Data r D) (N T W h : Nat) : Prop where
  large : N ≤ h ∧ 9 ≤ h ∧ D.C.natAbs+r.b ≤ h
  late : ∀ i < r.groups, ∀ j ≤ r.J, LateAt r D j i h (N*h)
  delays : ActiveDelays r D F.unit h
  reverse : Reverse.Bounded r.b (-D.C) ((r.b-1)*h+D.C.natAbs) (smallWidth r.b h)
  width : smallWidth r.b h ≤ r.b^h
  capture : ∀ {e d0 Y x k}, BridgeBoundary r.b e d0 h Y D.C →
    (2^k*r.x+(x+e))%(r.b-1) = 0 → FreshMark r.b e h Y x D.C →
    EarlyHit r.b e (r.b^h) Y T W x

theorem Prices.uniform (P : Prices F) (hr : r ∈ Obstruction.rows)
    (covered : Requests.Covered r D) :
    ∃ N₀ T W, ∀ N ≥ N₀, ∃ h₀, ∀ h ≥ h₀, Uniform F N T W h := by
  have hb := (Obstruction.row_radix hr).1
  obtain ⟨n₁,late⟩ := P.toBounds.late hr covered
  obtain ⟨n₂,delays⟩ := P.toBounds.delays hr covered
  obtain ⟨n₃,rev⟩ := eventual_reverse_bounds (show 3 ≤ r.b by omega) D.C (k:=1) (by decide)
  obtain ⟨n₄,T,W,finish⟩ := P.toBounds.capture hr covered
  refine ⟨n₁,T,W,?_⟩
  intro N large
  refine ⟨N+9+D.C.natAbs+r.b+n₂+n₃+n₄,?_⟩
  intro h hh
  have both := rev h (by omega)
  rw [Nat.div_one] at both
  refine ⟨⟨by omega,by omega,by omega⟩,?_,delays h (by omega),
    both.1,both.2,fun edge phase start => finish _ (by omega) edge phase start⟩
  intro i hi j hj p lo f clock order init seg ok ph bound
  exact Nat.le_trans (late h (by omega) i hi j hj clock order init seg ok ph bound)
    (Nat.mul_le_mul_right h large)

theorem Exits.path {T W : Nat} (out : Exits F e h Y x k N)
    (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (prices : Prices F) (facts : Uniform F N T W h)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hx : Permitted e x)
    (start : entryCutoff r.b d0 x D.C < h)
    (phase : (2^k*r.x+(x+e))%(r.b-1) = 0) :
    PhysicalPath r e (r.b^h) Y x T W := by
  have hb := (Obstruction.row_radix hr).1
  have hb3 : 3 ≤ r.b := by omega
  obtain ⟨large,hh,height⟩ := facts.large
  have timely (j s i) (hj : 2 ≤ j) (hj' : j ≤ r.J) (miss : ¬ Entry F e h Y x k N (j-1))
      (last : LastMarked (BlockMark r.b e h Y x D.C) j s)
      (tag : GroupAt r e h Y x k D.C j s i) : OnTime r D e h Y x j s i := by
    exact onTime_of_miss hr covered edge hx start hh (by omega) hj' phase facts.reverse
      facts.width (fun _ _ E => accept_small hb3 E) miss last tag
      (facts.late i (tag.lt hr) j hj')
  let label := fun j (_ : Nat) i a => F.bad j i ∧ F.label j i = a
  refine PhysicalPath.of_group_estimates hr hb3 hx edge (by omega) facts.reverse facts.width
    k (F.accept e h Y x k N) label ?_ ?_ ?_ ?_ ?_
  · intro j _ _ _ _ E small
    exact accept_small hb3 E (.inl small)
  · intro j hj hj' miss
    obtain ⟨s,mark,_⟩ := out.reach _ hj hj' miss
    exact ⟨s,mark⟩
  · intro j s i hj hj' miss last tag
    have bad := out.filter _ _ _ hj hj' miss last tag (out.after hj hj' miss last)
      (timely j s i hj hj' miss last tag)
    exact ⟨_,⟨bad,rfl⟩,prices.survive j i hj hj' (tag.lt hr) bad⟩
  · rintro j s i _ hj hj' miss last tag ⟨bad,rfl⟩ mem
    have gate := prices.gate (tag.lt hr) (j:=j) mem
    have needed := Requests.Required.survivor hr hj hj' mem
    have delay : AtSite r D j i (F.unit i) h (h^3+1) := facts.delays _ _ (by omega) needed gate
    have room := row_preceding hr
    have test := timing_consequence delay edge hb3 phase last tag
      (timely j s i hj (Nat.le_of_lt hj') miss last tag)
      (reset_room hb3 (by omega) height)
    refine ⟨out.rejected large hj hj' miss last tag test,test.unique,?_⟩
    rintro _ g _ _ earlier ⟨prior,rfl⟩ next
    exact prices.adjacent j i g hj hj' (tag.lt hr) (earlier.lt hr) bad prior next
  exact fun good => facts.capture edge phase (out.finalBlock good)

end Classification.General.Physical
