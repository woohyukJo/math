import Classification.General.SiteMarks

/-!
EntranceChain §3, the late last hold. The final nonnegative portion can
start either at the reset or after a later negative input. Translating
its clock changes the coefficient to the post-hold floor, with the phase
rotated inside that group.
-/

namespace Classification.General

namespace Chart

variable {b h P H d e O x u n l i : Nat} {s : State} {A : Int}

/-- The final state need not be inside the block. Its preceding state
    is still covered by the trace. -/
theorem Trace.closed_tail (tr : Trace b e P H O x u n A s) (S : Chart b h P H d A)
    (nonneg : 0 ≤ (run b P H A s n).depth) :
    ∃ l, PositiveTail b P H A s l n := by
  cases n with
  | zero =>
    refine ⟨0, Nat.le_refl _, ?_, fun _ _ _ => by omega, .inl rfl⟩
    intro j _ hj
    rwa [show j = 0 by omega]
  | succ n =>
    by_cases more : 0 ≤ (run b P H A s n).depth ∧ ¬ Holds b P H A (run b P H A s n)
    · obtain ⟨l, old⟩ := tr.positive_tail S (Nat.lt_succ_self n) more.1
      refine ⟨l, Nat.le_succ_of_le old.le, ?_, ?_, old.start⟩
      · intro j lo hi
        by_cases earlier : j ≤ n
        · exact old.above _ lo earlier
        rwa [show j = n+1 by omega]
      · intro j lo hi
        by_cases earlier : j < n
        · exact old.plain _ lo earlier
        rw [show j = n by omega]
        exact more.2
    refine ⟨n+1, Nat.le_refl _, ?_, fun _ _ _ => by omega, .inr ?_⟩
    · intro j lo hi
      rwa [show j = n+1 by omega]
    · rw [run]
      by_cases hold : Holds b P H A (run b P H A s n)
      · exact (S.reset (tr.valid n (Nat.lt_succ_self n)).upper hold).2.2.2.2
      have neg : (run b P H A s n).depth < 0 := Int.lt_of_not_ge fun ge => more ⟨ge, hold⟩
      have := negative_upper (b := b) (H := H) (A := A) neg
      have := Int.le_natAbs (a := A)
      rw [ordinary hold]
      dsimp only
      omega

/-- No tentative extra step is appended at the final clock. -/
theorem PositiveTail.to_exit (tail : PositiveTail b P H A s l n) :
    ExactPortion b A (run b P H A s l).clock (run b P H A s n).clock
      (values b P H A s l n) := by
  intro t low high
  obtain ⟨j, hj, hn, rfl⟩ := tail.source low (Nat.lt_succ_of_lt high)
  have lt : j < n := Nat.lt_of_le_of_ne hn (by intro e; subst j; omega)
  have step : run b P H A s (j+1) =
      ⟨(run b P H A s j).clock+1, raw b H A (run b P H A s j)⟩ :=
    ordinary (tail.plain _ hj lt)
  have out := tail.input (Nat.le_succ_of_le hj) lt
  have pos := tail.above (j+1) (Nat.le_succ_of_le hj) lt
  rw [step] at out pos
  dsimp only at out pos
  rw [out, Int.toNat_of_nonneg pos, tail.input hj hn, raw, if_pos (tail.above _ hj hn)]

theorem run_clock_mono (b P H : Nat) (A : Int) (s : State) (le : i ≤ n) :
    (run b P H A s i).clock ≤ (run b P H A s n).clock := by
  induction n with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · apply Nat.le_trans (ih (by omega))
      rw [run, advance]
      split <;> dsimp only <;> omega
    · exact Nat.le_refl _

end Chart

namespace Matched

variable {b h q lo hi : Nat} {A p : Int} {x : Nat → Nat}

/-- A multiple qQ of the top digit can be removed for every input below
    bQ. The translated portion can span several Q-cells. -/
theorem digits_top (hb : 2 ≤ b) {t : Nat} (hh : 1 ≤ h)
    (ht : q*b^(h-1)+t < b^h) :
    digits b (q*b^(h-1)+t) = q + digits b t := by
  let Q := b^(h-1)
  have hp : 0 < Q := Nat.pow_pos (by omega)
  have wide : b^h = b*Q := by
    unfold Q
    rw [← Nat.pow_succ', show (h-1).succ = h by omega]
  change q*Q+t < b^h at ht
  rw [wide] at ht
  have split : t = t/Q*Q+t%Q := by rw [Nat.mul_comm, Nat.div_add_mod]
  have add : q*Q+t = (q+t/Q)*Q+t%Q := by
    rw [Nat.add_mul, Nat.add_assoc]
    exact congrArg (q*Q+·) split
  have digit : q+t/Q < b := by
    apply Nat.lt_of_mul_lt_mul_right (a := Q)
    omega
  have rem := Nat.mod_lt t hp
  have sep := digits_prefix hb (t/Q) (h-1) _ rem
  rw [← split, digits_small hb (t/Q) (by omega)] at sep
  change digits b (q*Q+t) = _
  rw [add, digits_prefix hb _ _ _ rem, digits_small hb (q+t/Q) digit, sep, Nat.add_assoc]

/-- Exact time translation through the full remaining range to b^h. -/
theorem drop_top (hb : 2 ≤ b) (hh : 1 ≤ h) (seg : ExactPortion b A lo hi x)
    (start : q*b^(h-1) ≤ lo) (stop : hi ≤ b^h) :
    ExactPortion b (A-q) (lo-q*b^(h-1)) (hi-q*b^(h-1)) (drop (q*b^(h-1)) 0 x) := by
  intro t left right
  have low : lo ≤ q*b^(h-1)+t := by omega
  have high : q*b^(h-1)+t < hi := by omega
  have eq := seg _ low high
  rw [Chart.positive, digits_top hb hh (Nat.lt_of_lt_of_le high stop)] at eq
  simp only [Chart.positive, drop, Nat.sub_zero, ← Nat.add_assoc]
  omega

theorem drop_top_phase (hb : 2 ≤ b) (hh : 1 ≤ h) (hq : q < b)
    (seg : ExactPortion b A lo hi x) (phase : PortionPhase b A lo hi x p)
    (le : lo ≤ hi) (start : q*b^(h-1) ≤ lo) (stop : hi ≤ b^h) :
    PortionPhase b (A-q) (lo-q*b^(h-1)) (hi-q*b^(h-1)) (drop (q*b^(h-1)) 0 x)
      ((2 : Int)^(q*b^(h-1))*p) := by
  apply (drop_top hb hh seg start stop).phase hb
  have atStart := normal_drop hb start (Nat.zero_le (x lo)) (phase lo (Nat.le_refl _) le)
  rwa [coefficient, digits_zero, Int.ofNat_zero, Int.add_zero, digits_shift hb,
    digits_small hb q hq] at atStart

end Matched

namespace SiteTiming

open FiniteEntrance

/-- A test on the final nonnegative part of a physical block.
The time origin is shifted by T. The lag and the condition on the
terminal height can be chosen independently. -/
def EndLaw (r : Obstruction.Row) (g : Nat) (a : Int) (h F T lag : Nat)
    (result : Nat → Prop) : Prop :=
  ∀ {p : Int} {lo : Nat} {f : Nat → Nat}, lag < lo → lo ≤ r.b^h-T →
    f lo ≤ F → ExactPortion r.b a lo (r.b^h-T) f →
    Matched.Group r g p → PortionPhase r.b a lo (r.b^h-T) f p →
    (∀ t, lo ≤ t → t ≤ r.b^h-T → f t < r.b^h) → result (f (r.b^h-T))

/-- The cubic late-entry test is the special case of a one-sided bound. -/
def LatePeak (r : Obstruction.Row) (g : Nat) (a : Int) (h F T R : Nat) : Prop :=
  EndLaw r g a h F T (h^3) (fun y => y ≤ R)

def resetHeight (r : Obstruction.Row) (D : Requests.Data) (j h : Nat) :=
  (r.b-1)*h + (D.C+j).natAbs

def LateAt (r : Obstruction.Row) (D : Requests.Data) (j i h R : Nat) :=
  LatePeak r (Obstruction.nextGroup r.table i) (post r D j i) h (resetHeight r D j h)
    (time r D j i * r.b^(h-1)) R

variable {r : Obstruction.Row} {D : Requests.Data}
  {g h T F R K q lo n l : Nat} {A a p : Int} {f : Nat → Nat} {s : Chart.State}

/-- An explicit delayed bound at one fixed floor suffices whenever its
    onset U(F) has passed. This is the late-entry input of ExactFloor (2). -/
theorem late_of_delayed {U : Nat → Nat} (onset : U F ≤ h^3+1)
    (bound : ∀ {p : Int} {lo hi : Nat} {f : Nat → Nat}, U F ≤ lo → lo ≤ hi → f lo ≤ F →
      ExactPortion r.b a lo hi f → Matched.Group r g p → PortionPhase r.b a lo hi f p →
      f hi ≤ K*(F+1)) : LatePeak r g a h F T (K*(F+1)) := by
  intro p lo f late le init path ok phase _
  exact bound (Nat.le_trans onset late) le init path ok phase

theorem late_of_subcritical {d : Int} (below : a ≤ d-1)
    (peak : Matched.LinearPeak r.b d K (Matched.Group r g)) :
    LatePeak r g a h F T (K*(F+1)) := by
  intro p lo f _ le init path ok phase _
  exact Nat.le_trans (peak below le path ok phase) (Nat.mul_le_mul_left _ (Nat.succ_le_succ init))

theorem EndLaw.translated {lag : Nat} {result : Nat → Prop}
    (peak : EndLaw r g a h F (q*r.b^(h-1)) lag result)
    (hr : r ∈ Obstruction.rows) (hh : 9 ≤ h) (hq : q < r.b) (coef : A-q = a)
    (late : q*r.b^(h-1)+lag < lo) (le : lo ≤ r.b^h) (init : f lo ≤ F)
    (seg : ExactPortion r.b A lo (r.b^h) f) (ok : Matched.Group r g p)
    (phase : PortionPhase r.b A lo (r.b^h) f p)
    (below : ∀ t, lo ≤ t → t ≤ r.b^h → f t < r.b^h) : result (f (r.b^h)) := by
  have := (Obstruction.row_radix hr).1
  have hb : 2 ≤ r.b := by omega
  have start : q*r.b^(h-1) ≤ lo := by omega
  have maxClock := Nat.le_refl (r.b^h)
  have path := Matched.drop_top hb (by omega) seg start maxClock
  have normal := Matched.drop_top_phase hb (by omega) hq seg phase le start maxClock
  rw [coef] at path normal
  have group := Matched.rotates_group hr (by omega : 8 ≤ h-1) g (q*r.b^(h-1))
    (Nat.dvd_mul_left _ _) p ok
  have first : Matched.drop (q*r.b^(h-1)) 0 f (lo-q*r.b^(h-1)) ≤ F := by
    rwa [Matched.drop_eval _ _ start, Nat.sub_zero]
  have low := peak (by omega) (by omega) first path group normal (fun t hs ht => by
    rw [Matched.drop, Nat.sub_zero]
    exact below _ (by omega) (by omega))
  rwa [Matched.drop_eval _ _ (Nat.le_trans start le), Nat.sub_zero] at low

theorem EndLaw.exit {lag : Nat} {result : Nat → Prop}
    (peak : EndLaw r g a h F (q*r.b^(h-1)) lag result)
    (hr : r ∈ Obstruction.rows) (hh : 9 ≤ h) (coef : A-q = a)
    (tail : Chart.PositiveTail r.b (r.b^h) ((r.b-1)*h) A s l n)
    (late : q*r.b^(h-1)+lag < (Chart.run r.b (r.b^h) ((r.b-1)*h) A s l).clock)
    (last : (Chart.run r.b (r.b^h) ((r.b-1)*h) A s n).clock = r.b^h)
    (init : (Chart.run r.b (r.b^h) ((r.b-1)*h) A s l).depth.toNat ≤ F)
    (ok : Matched.Group r g p)
    (normal : Chart.Normal r.b A (Chart.run r.b (r.b^h) ((r.b-1)*h) A s l) p)
    (upper : ∀ i, (Chart.run r.b (r.b^h) ((r.b-1)*h) A s i).depth < ↑(r.b^h : Nat)) :
    result (Chart.run r.b (r.b^h) ((r.b-1)*h) A s n).depth.toNat := by
  have := (Obstruction.row_radix hr).1
  have hb : 2 ≤ r.b := by omega
  have le := Chart.run_clock_mono r.b (r.b^h) ((r.b-1)*h) A s tail.le
  rw [last] at le
  have hq : q < r.b := by
    apply Nat.lt_of_mul_lt_mul_right (a := r.b^(h-1))
    rw [← Nat.pow_succ', show (h-1).succ = h by omega]
    omega
  have seg := tail.to_exit
  have endpoint := tail.input tail.le (Nat.le_refl _)
  rw [last] at seg endpoint
  rw [← endpoint]
  apply peak.translated hr hh hq coef late le _ seg ok
  · apply seg.phase hb
    rw [tail.input (Nat.le_refl _) tail.le,
      Int.toNat_of_nonneg (tail.above _ (Nat.le_refl _) tail.le)]
    exact normal
  · intro t low high
    obtain ⟨j, hj, hj', rfl⟩ := tail.source low (by omega)
    rw [tail.input hj hj']
    have := upper j
    omega
  · rw [tail.input (Nat.le_refl _) tail.le]
    exact init

theorem LatePeak.translated (peak : LatePeak r g a h F (q*r.b^(h-1)) R)
    (hr : r ∈ Obstruction.rows) (hh : 9 ≤ h) (hq : q < r.b) (coef : A-q = a)
    (late : q*r.b^(h-1)+h^3 < lo) (le : lo ≤ r.b^h) (init : f lo ≤ F)
    (seg : ExactPortion r.b A lo (r.b^h) f) (ok : Matched.Group r g p)
    (phase : PortionPhase r.b A lo (r.b^h) f p)
    (below : ∀ t, lo ≤ t → t ≤ r.b^h → f t < r.b^h) : f (r.b^h) ≤ R :=
  EndLaw.translated (lag:=h^3) (result:=fun y => y ≤ R) peak hr hh hq coef
    late le init seg ok phase below

theorem LatePeak.exit (peak : LatePeak r g a h F (q*r.b^(h-1)) R)
    (hr : r ∈ Obstruction.rows) (hh : 9 ≤ h) (coef : A-q = a)
    (tail : Chart.PositiveTail r.b (r.b^h) ((r.b-1)*h) A s l n)
    (late : q*r.b^(h-1)+h^3 < (Chart.run r.b (r.b^h) ((r.b-1)*h) A s l).clock)
    (last : (Chart.run r.b (r.b^h) ((r.b-1)*h) A s n).clock = r.b^h)
    (init : (Chart.run r.b (r.b^h) ((r.b-1)*h) A s l).depth.toNat ≤ F)
    (ok : Matched.Group r g p)
    (normal : Chart.Normal r.b A (Chart.run r.b (r.b^h) ((r.b-1)*h) A s l) p)
    (upper : ∀ i, (Chart.run r.b (r.b^h) ((r.b-1)*h) A s i).depth < ↑(r.b^h : Nat)) :
    (Chart.run r.b (r.b^h) ((r.b-1)*h) A s n).depth.toNat ≤ R :=
  EndLaw.exit (lag:=h^3) (result:=fun y => y ≤ R) peak hr hh coef
    tail late last init ok normal upper

variable {i j e d0 Y x k stamp t u t' u' B : Nat}

theorem post_le (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D) :
    post r D j i ≤ D.C := by
  have size := covered.shape.2.2.1
  have pos : 0 < r.table.second.length := (Obstruction.row_groups hr).1
  rw [post]
  split
  · unfold Requests.Data.floorMin
    cases eq : D.floor.min? with
    | none =>
      rw [List.min?_eq_none_iff.mp eq, List.length_nil] at size
      omega
    | some a =>
      have mem := ((List.min?_eq_some_iff Int.le_refl
        (fun a b => by rw [Int.min_def]; split <;> simp)
        (fun _ _ _ => Int.le_min) (fun _ _ _ _ => Int.le_antisymm)).mp eq).1
      exact covered.floors a mem
  · have inside : Obstruction.nextGroup r.table i < D.floor.length := by
      rw [size]
      exact Nat.mod_lt _ pos
    rw [List.getElem?_eq_getElem inside]
    exact covered.floors _ (List.getElem_mem inside)

theorem time_sub (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D) :
    D.C+j-time r D j i = post r D j i := by
  have := post_le (j := j) (i := i) hr covered
  unfold time
  omega

/-- Transfer any terminal estimate at the coefficient after removing
q time cells. A negative final depth costs no upper allowance. -/
theorem arrival_of_end {lag : Nat} {result : Nat → Prop}
    (hr : r ∈ Obstruction.rows)
    (coef : D.C+↑(j+1 : Nat)-q = a)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hh : 9 ≤ h) (hj : j+2 ≤ r.b)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (E : FirstEntry r.b e h Y x (j+1) D.C t u)
    (tr : BlockTrace r.b e h Y x j t u t' u' B D.C) (room : B ≤ r.b^h)
    (last : LastMarked (BlockMark r.b e h Y x D.C) (j+1) stamp)
    (tag : GroupAt r e h Y x k D.C (j+1) stamp i)
    (peak : EndLaw r (Obstruction.nextGroup r.table i) a h
      (resetHeight r D (j+1) h) (q*r.b^(h-1)) lag result)
    (late : q*r.b^(h-1)+lag <
      (stateAt r.b h D.C (j+1) u (stamp-(t+1))).clock) :
    u' < B ∨ r.b^h ≤ u'+1 ∨ ∃ y, r.b^h = u'+1+y ∧ result y := by
  have := (Obstruction.row_radix hr).1
  have hb : 3 ≤ r.b := by omega
  have inside : j+1 < r.b := hj
  obtain ⟨_, S, _⟩ := edge.chart hb inside
  rcases tr.exit_cases edge hb hj room with ⟨endClock, endDepth⟩ | ⟨_, _, early⟩
  · right
    by_cases low : 0 ≤ (stateAt r.b h D.C (j+1) u (t'-t)).depth
    · obtain ⟨l, hl, eq, group, count⟩ := tag.of_last E tr last
      rw [eq, Nat.add_sub_cancel_left, stateAt] at late
      rw [eq] at last
      have hold := (E.mark_iff inside tr.trace hl).mp last.1
      obtain ⟨s, tail⟩ := tr.trace.closed_tail S low
      have after : l < s := Nat.lt_of_not_ge fun back => tail.plain l back hl hold
      have first := tail.small (Nat.le_refl _) (Or.inr ⟨l, hl, Or.inl hold⟩)
      have stillLate := Nat.lt_of_lt_of_le late
        (Chart.run_clock_mono _ _ _ _ _ (Nat.le_of_lt after))
      have same : countAt r.b h D.C (j+1) u s = countAt r.b h D.C (j+1) u (t'-t) :=
        (Chart.count_constant tail.le tail.plain).symm
      let exp := k+(t+1)+countAt r.b h D.C (j+1) u s
      have marker : exp % r.groups = Obstruction.nextGroup r.table i := by
        rw [group, preGroup]
        change exp % r.groups =
          ((k+(t+1)+countAt r.b h D.C (j+1) u l) % r.groups+1) % r.groups
        unfold exp
        rw [same, count, Nat.mod_add_mod, Nat.add_assoc (k+(t+1))]
      have ok : Matched.Group r (Obstruction.nextGroup r.table i) ↑(2^exp*r.x : Nat) :=
        ⟨exp, marker, rfl⟩
      have norm := E.normal_at edge hb inside phase s
      have upper := S.run_upper (s := Chart.enter (r.b^h) u)
        (by simp only [Chart.enter]; omega)
      have bound := peak.exit hr hh coef tail stillLate endClock first ok norm upper
      right
      refine ⟨_,?_,bound⟩
      unfold stateAt at low
      rw [endDepth] at low ⊢
      simp only [Chart.enter] at low ⊢
      omega
    · left
      unfold stateAt at low
      rw [endDepth] at low
      simp only [Chart.enter] at low
      omega
  · exact Or.inl early

/-- A late last hold has a small arrival on the left, or reaches the
    right endpoint within the exact late-growth allowance R. -/
theorem late_arrival (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hh : 9 ≤ h) (hj : j+2 ≤ r.b)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (E : FirstEntry r.b e h Y x (j+1) D.C t u)
    (tr : BlockTrace r.b e h Y x j t u t' u' B D.C) (room : B ≤ r.b^h)
    (last : LastMarked (BlockMark r.b e h Y x D.C) (j+1) stamp)
    (tag : GroupAt r e h Y x k D.C (j+1) stamp i)
    (peak : LateAt r D (j+1) i h R)
    (late : time r D (j+1) i*r.b^(h-1)+h^3 <
      (stateAt r.b h D.C (j+1) u (stamp-(t+1))).clock) :
    u' < B ∨ r.b^h ≤ u'+1+R := by
  rcases arrival_of_end (q:=time r D (j+1) i) (lag:=h^3) (result:=fun y => y ≤ R)
      hr (time_sub hr covered) edge hh hj phase E tr room last tag peak late with
    tiny | above | ⟨y,eq,le⟩
  · exact .inl tiny
  · exact .inr (by omega)
  · exact .inr (by omega)

/-- A linear entry floor b*h covers every reset in this row once h
    dominates the coefficient. This specializes the delay assumption
    to the scale used in ExactFloor (2). -/
theorem lateAt_of_delayed {U : Nat → Nat} (hj : j < r.b) (hh : D.C.natAbs+r.b ≤ h)
    (onset : U (r.b*h) ≤ h^3+1)
    (bound : ∀ {p : Int} {lo hi : Nat} {f : Nat → Nat},
      U (r.b*h) ≤ lo → lo ≤ hi → f lo ≤ r.b*h →
      ExactPortion r.b (post r D j i) lo hi f → Matched.Group r (Obstruction.nextGroup r.table i) p →
      PortionPhase r.b (post r D j i) lo hi f p → f hi ≤ K*(r.b*h+1)) :
    LateAt r D j i h (K*(r.b*h+1)) := by
  have init : resetHeight r D j h ≤ r.b*h := by
    have size := Int.natAbs_add_le D.C (j : Int)
    change (D.C+j).natAbs ≤ D.C.natAbs+j at size
    have eq : (r.b-1)*h+h = r.b*h := by
      rw [← Nat.succ_mul, show (r.b-1).succ = r.b by omega]
    unfold resetHeight
    omega
  intro p lo f late le start seg ok phase _
  exact bound (Nat.le_trans onset late) le (Nat.le_trans start init) seg ok phase

variable {accept : Nat → Nat → Prop}

/-- Only acceptance of the two small arrival types at the actual next
    entry is required. This implication also works at the terminal J. -/
theorem onTime_of_entry (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hh : 9 ≤ h) (hj : 1 ≤ j) (hj' : j ≤ r.J)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (limit : Reverse.Bounded r.b (-D.C) ((r.b-1)*h+D.C.natAbs) B) (room : B ≤ r.b^h)
    (F : FirstEntry r.b e h Y x (j-1) D.C t' u')
    (small : u' < B ∨ r.b^h ≤ u'+1+R → accept (j-1) (blockStart (r.b^h) Y (j-1)+u'))
    (miss : ¬ Accepted r.b e (r.b^h) Y x accept (j-1))
    (last : LastMarked (BlockMark r.b e h Y x D.C) j stamp)
    (tag : GroupAt r e h Y x k D.C j stamp i)
    (peak : LateAt r D j i h R) : OnTime r D e h Y x j stamp i := by
  have := (Obstruction.row_radix hr).1
  have hb : 3 ≤ r.b := by omega
  have := row_preceding hr
  cases j with
  | zero => omega
  | succ j =>
    intro t u E
    apply Nat.le_of_not_gt
    intro late
    have adj : j+2 ≤ r.b := by omega
    have tr := edge.block_trace hb adj E F limit room
    exact miss (F.accepted (small (late_arrival hr covered edge hh adj phase E tr room
      last tag peak late)))

theorem onTime_of_miss (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hx : Permitted e x)
    (cut : entryCutoff r.b d0 x D.C < h) (hh : 9 ≤ h) (hj : 1 ≤ j) (hj' : j ≤ r.J)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (limit : Reverse.Bounded r.b (-D.C) ((r.b-1)*h+D.C.natAbs) B) (room : B ≤ r.b^h)
    (small : ∀ t' u', FirstEntry r.b e h Y x (j-1) D.C t' u' →
      u' < B ∨ r.b^h ≤ u'+1+R → accept (j-1) (blockStart (r.b^h) Y (j-1)+u'))
    (miss : ¬ Accepted r.b e (r.b^h) Y x accept (j-1))
    (last : LastMarked (BlockMark r.b e h Y x D.C) j stamp)
    (tag : GroupAt r e h Y x k D.C j stamp i)
    (peak : LateAt r D j i h R) : OnTime r D e h Y x j stamp i := by
  have := (Obstruction.row_radix hr).1
  have := row_preceding hr
  obtain ⟨t', u', F⟩ :=
    edge.first_entry (by omega) hx cut (by omega : j-1+2 ≤ r.b)
  exact onTime_of_entry hr covered edge hh hj hj' phase limit room F
    (small t' u' F) miss last tag peak

end SiteTiming

end Classification.General
