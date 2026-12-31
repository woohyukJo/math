import Classification.General.LastWidths

/-!
A full crossing carries the group following the last hold to the next
entrance, even if the next block has several holds. In particular, if
the terminal list was missed then any last hold of block one is in the
time window and all the right entrances to that block are excluded.
-/

namespace Classification.General

open FiniteEntrance Launch Physical

theorem FiniteEntrance.GroupAt.arrival_next
    {r : Obstruction.Row} {e d0 h Y x k j s g t u t' u' B : Nat} {A : Int}
    (tag : GroupAt r e h Y x k A (j+1) s g)
    (hr : r ∈ Obstruction.rows) (hh : 8 ≤ h)
    (edge : BridgeBoundary r.b e d0 h Y A) (hj : j+2 ≤ r.b)
    (E : FirstEntry r.b e h Y x (j+1) A t u)
    (tr : BlockTrace r.b e h Y x j t u t' u' B A)
    (room : B ≤ r.b^h) (large : B ≤ u')
    (last : LastMarked (BlockMark r.b e h Y x A) (j+1) s) :
    Obstruction.nextGroup r.table g = arrival r k t' := by
  have hb := (Obstruction.row_radix hr).1
  rcases tr.exit_cases edge (by omega) hj room with ⟨endClock,_⟩ | ⟨_,_,small⟩
  · obtain ⟨i,_,_,group,count⟩ := tag.of_last E tr last
    have ticks := state_clock r.b h A (j+1) u (t'-t)
    have clock : (stateAt r.b h A (j+1) u (t'-t)).clock = r.b^h := endClock
    have ht := tr.earlier
    have eq : k+(t'+1) = (k+(t+1)+countAt r.b h A (j+1) u i+1)+r.b^h := by omega
    rw [group,preGroup,arrival]
    change ((k+(t+1)+countAt r.b h A (j+1) u i) % r.groups + 1) % r.groups = _
    rw [Nat.mod_add_mod,eq,← Nat.add_mod_mod _ (r.b^h),
      Nat.mod_eq_zero_of_dvd (Obstruction.groups_dvd_width hr hh),Nat.add_zero]
  omega

namespace Physical

variable {r : Obstruction.Row} {D : Requests.Data} {F : Data r D}
  {e d0 h Y x k N T W t u t' u' s g i L I M U : Nat}

/-- Data at the two last physical entrances under the hypothesis
that no fresh hold occurs in the terminal block. -/
structure LastPair (F : Data r D) (e d0 h Y x k N T W t u t' u' : Nat) : Prop where
  row : r ∈ Obstruction.rows
  covered : Requests.Covered r D
  boundary : BridgeBoundary r.b e d0 h Y D.C
  phase : (2^k*r.x+(x+e))%(r.b-1) = 0
  facts : Uniform F N T W h
  ready : LaunchAt F h
  one : FirstEntry r.b e h Y x 1 D.C t u
  zero : FirstEntry r.b e h Y x 0 D.C t' u'
  trace : BlockTrace r.b e h Y x 0 t u t' u' (smallWidth r.b h) D.C
  miss : ¬ FreshMark r.b e h Y x D.C

namespace LastPair

variable (p : LastPair F e d0 h Y x k N T W t u t' u')
include p

theorem beyond : 3*((r.b-1)*h) < 2*u' := by
  obtain ⟨_,_,_,plan,large⟩ := p.ready.common
  have order := cutoff_order large
  apply Nat.lt_of_not_ge
  intro narrow
  exact p.miss (p.zero.narrow_fresh p.boundary p.phase p.facts.reverse p.facts.width
    (plan.kits h (by omega)) p.ready.large plan.high narrow)

theorem outside : smallWidth r.b h ≤ u' := by
  have hb := (Obstruction.row_radix p.row).1
  have := Nat.mul_le_mul_right h (by omega : 2 ≤ r.b-1)
  have := p.beyond
  unfold smallWidth
  omega

/-- No terminal miss can follow a hold-free suffix starting at R.
In particular the last hold exists and comes strictly after R. -/
theorem after_R : ∃ s, BlockMark r.b e h Y x D.C 1 s ∧
    r.b^(h-2) < (stateAt r.b h D.C 1 u (s-(t+1))).clock := by
  obtain ⟨_,_,_,plan,large⟩ := p.ready.common
  have hb := plan.base
  have hh := p.ready.large
  apply Classical.byContradiction
  intro fail
  have early : MarksThrough r.b e h Y x 1 t u (1*r.b^(h-2)) D.C := by
    intro s hold
    rw [Nat.one_mul]
    exact Nat.le_of_not_gt (fun late => fail ⟨s,hold,late⟩)
  have fit : 1*r.b^(h-2) < r.b^h := by
    rw [Nat.one_mul]
    exact Nat.pow_lt_pow_of_lt (by omega) (by omega)
  rcases p.one.free_tail p.boundary hb (by omega) p.phase p.trace fit early with
    small | ⟨X,run,init,positive,exit⟩
  · exact Nat.not_lt.mpr p.outside small
  have stop := plan.full_end large (Nat.le_refl 1) (by decide) X run init positive u' exit
  rw [Nat.mul_zero,Nat.zero_mul] at stop
  have := p.beyond
  omega

theorem on_time (last : LastMarked (BlockMark r.b e h Y x D.C) 1 s)
    (tag : GroupAt r e h Y x k D.C 1 s g) : SiteTiming.OnTime r D e h Y x 1 s g := by
  intro v w start
  obtain ⟨rfl,rfl⟩ := p.one.unique start
  apply Nat.le_of_not_gt
  intro late
  have hb := (Obstruction.row_radix p.row).1
  have hh := p.ready.large
  have top := (Obstruction.row_first_empty p.row).start
  have peak : SiteTiming.LateAt r D 1 g h (N*h) := p.facts.late g (tag.lt p.row) 1 (by omega)
  rcases SiteTiming.late_arrival p.row p.covered p.boundary (by omega) (by omega)
      p.phase p.one p.trace p.facts.width last tag peak late with tiny|right
  · exact Nat.not_lt.mpr p.outside tiny
  obtain ⟨_,_,_,plan,large⟩ := p.ready.common
  have order := cutoff_order large
  have le : N*h ≤ Projection.square h := Nat.mul_le_mul_right _ p.facts.large.1
  exact p.miss (p.zero.zero_fresh p.boundary p.phase (plan.kits h (by omega)) (by omega))

theorem single (last : LastMarked (BlockMark r.b e h Y x D.C) 1 s)
    (tag : GroupAt r e h Y x k D.C 1 s g) :
    SiteTiming.Consequence r D e h Y x k 1 s g (F.unit g) := by
  have base := (Obstruction.row_radix p.row).1
  have hb : 3 ≤ r.b := by omega
  exact SiteTiming.timing_consequence (p.facts.delays.initial p.row (tag.lt p.row))
    p.boundary hb p.phase last tag (p.on_time last tag)
    (SiteTiming.reset_room hb (by omega) p.facts.large.2.2)

theorem left (entry : Entry F e h Y x k N 1)
    (last : LastMarked (BlockMark r.b e h Y x D.C) 1 s)
    (tag : GroupAt r e h Y x k D.C 1 s g) :
    g = arrival r k t ∧ F.leftSide h k 1 t u := by
  obtain ⟨eq,far,_⟩ := (p.single last tag).entrance t u p.one
  change g = arrival r k t at eq
  refine ⟨eq,?_⟩
  rcases (accept_iff p.one).mp entry with good|right
  · exact good
  change r.b^h ≤ u+1+SiteTiming.height r D 1 (arrival r k t) (F.unit (arrival r k t)) h (N*h) at right
  rw [← eq] at right
  have le := Nat.mul_le_mul_right h p.facts.large.1
  have hpos := p.ready.large
  have cmp : h*h ≤ h^3 := by
    rw [← Nat.pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  unfold SiteTiming.height at far right
  omega

end LastPair
end Physical
end Classification.General
