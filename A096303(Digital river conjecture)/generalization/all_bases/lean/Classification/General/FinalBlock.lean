import Classification.General.FinalArrival

/-!
EntranceChain §3, end of the chain. A missed terminal list would leave
a unique hold in block one. Its delay is bounded by the left entrance
width. The next two phase groups decide which estimate applies.
-/

namespace Classification.General.Physical

open Launch FiniteEntrance

variable {r : Obstruction.Row} {D : Requests.Data} {F : Data r D}
  {e d0 h Y x k N T W t u t' u' s g : Nat}

namespace LastPair

variable (p : LastPair F e d0 h Y x k N T W t u t' u')
include p

/-- A miss would require an input strictly after R and strictly before
Q. We also retain the actual width of that entrance. -/
theorem clock_window (entry : Entry F e h Y x k N 1)
    (last : LastMarked (BlockMark r.b e h Y x D.C) 1 s)
    (tag : GroupAt r e h Y x k D.C 1 s g) :
    let clock := (stateAt r.b h D.C 1 u (s-(t+1))).clock
    r.b^(h-2) < clock ∧ clock ≤ F.left 1 g * r.b^(h-2) ∧ clock < r.b^(h-1) := by
  have hb := (Obstruction.row_radix p.row).1
  have top := (Obstruction.row_first_empty p.row).start
  obtain ⟨eq,good⟩ := p.left entry last tag
  obtain ⟨pos,lt,high⟩ := p.ready.widths 1 (by decide) (by omega) g (tag.lt p.row)
  unfold Data.leftSide at good
  rw [← eq] at good
  obtain ⟨i,early,small,first⟩ := LeftLaunch.first_hold hb p.ready.large pos lt high good
  have below : i < r.b^h := Nat.lt_of_lt_of_le small
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
  have hit := p.one.mark_of_early_hold p.boundary (by omega) (by omega)
    p.facts.reverse (Nat.le_refl _) p.facts.width below first.hit
  have test := p.single last tag
  have clock : (stateAt r.b h D.C 1 u (s-(t+1))).clock = i := by
    rw [← test.unique _ hit,Nat.add_sub_cancel_left]
    exact first.clock i (Nat.le_refl _)
  obtain ⟨v,mark,past⟩ := p.after_R
  rw [test.unique v mark,clock] at past
  dsimp only
  rw [clock]
  exact ⟨past,early,small⟩

/-- Two units of delay are available when the group following the hold
supports the early condition at C-1. -/
theorem two_cells (last : LastMarked (BlockMark r.b e h Y x D.C) 1 s)
    (tag : GroupAt r e h Y x k D.C 1 s g)
    (time : (stateAt r.b h D.C 1 u (s-(t+1))).clock ≤ 2*r.b^(h-2))
    (low : LowerReady r D h (Obstruction.nextGroup r.table g)) : False := by
  obtain ⟨_,_,_,plan,large⟩ := low
  have hb := plan.base
  have hh := p.ready.large
  have fit : 2*r.b^(h-2) < r.b^h :=
    Nat.lt_trans (MultipleShift.width_lt (by omega) (by omega : 2 < r.b) (h-2))
      (Nat.pow_lt_pow_of_lt (by omega) (by omega))
  rcases tag.free_tail p.one p.boundary hb (by omega) p.phase p.trace fit last time with
    tiny | ⟨X,run,init,pos,exit⟩
  · exact Nat.not_lt.mpr p.outside tiny
  have terminal := plan.full_end large (by decide : 1 ≤ 2) (Nat.le_refl _)
  rw [show D.C-1+↑(2 : Nat) = D.C+↑(0+1 : Nat) by omega] at terminal
  have stop := terminal X run init pos u' exit
  rw [Nat.mul_zero,Nat.zero_mul] at stop
  exact Nat.not_le_of_gt p.beyond (by omega)

/-- Removing Q clocks gives a one-cell arrival at block zero. A full
crossing identifies its incoming group, so the lower coefficient to
use there belongs to the second successor of the old group. -/
theorem extra_cell (last : LastMarked (BlockMark r.b e h Y x D.C) 1 s)
    (tag : GroupAt r e h Y x k D.C 1 s g)
    (time : (stateAt r.b h D.C 1 u (s-(t+1))).clock < r.b^(h-1))
    (low : LowerReady r D h
      (Obstruction.nextGroup r.table (Obstruction.nextGroup r.table g))) : False := by
  obtain ⟨_,_,_,plan,large⟩ := p.ready.common
  have hb := plan.base
  have hh := p.ready.large
  have enough := cutoff_order large
  have kit := plan.kits (h-1) (by omega)
  have fit := width_lt (h:=h) (by omega : 2 ≤ r.b) (by omega) (by omega : 1 < r.b)
  rcases tag.free_tail p.one p.boundary hb (by omega) p.phase p.trace fit last
      (by simpa only [Nat.one_mul] using Nat.le_of_lt time) with
    tiny | ⟨X,run,init,pos,exit⟩
  · exact Nat.not_lt.mpr p.outside tiny
  have terminal := ordinary_end kit (by omega : 1 ≤ h) (Nat.le_refl 1)
    (by omega) plan.high
  have small := terminal X (run.enlarge group_all) init pos u' exit
  rw [Nat.mul_one] at small
  have next := tag.arrival_next p.row (by omega) p.boundary (by omega)
    p.one p.trace p.facts.width p.outside last
  rw [next] at low
  obtain ⟨_,_,_,boot,cut⟩ := low
  exact p.miss (p.zero.extra_fresh p.boundary p.phase p.facts.reverse p.facts.width
    kit hh boot cut small)

/-- Each width alternative contradicts the time window of a miss. -/
theorem impossible (hx : Permitted e x) (entry : Entry F e h Y x k N 1) : False := by
  have hb := (Obstruction.row_radix p.row).1
  obtain ⟨v,hit,_⟩ := p.after_R
  obtain ⟨s,last⟩ := last_marked (by omega : 2 ≤ r.b) hx
    (blockMark_raw p.boundary (by omega) 1) ⟨v,hit⟩
  obtain ⟨g,tag⟩ := BlockMark.group (r:=r) last.1 k
  obtain ⟨late,early,short⟩ := p.clock_window entry last tag
  rcases p.ready.first g (tag.lt p.row) with narrow | ⟨two,low⟩ | extra
  · have := Nat.mul_le_mul_right (r.b^(h-2)) narrow
    rw [Nat.one_mul] at this
    omega
  · exact p.two_cells last tag (Nat.le_trans early
      (Nat.mul_le_mul_right (r.b^(h-2)) two)) low
  exact p.extra_cell last tag short extra

end LastPair

/-- The finalBlock field follows from the timing data and the early
launch conditions, independently of the later obstruction filter. -/
theorem exits_finalBlock (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (facts : Uniform F N T W h) (ready : LaunchAt F h)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hx : Permitted e x)
    (cut : entryCutoff r.b d0 x D.C < h)
    (phase : (2^k*r.x+(x+e))%(r.b-1) = 0) :
    Entry F e h Y x k N 1 → FreshMark r.b e h Y x D.C := by
  intro entry
  apply Classical.byContradiction
  intro miss
  have hb := (Obstruction.row_radix hr).1
  obtain ⟨t,u,E⟩ := edge.first_entry (by omega) hx cut (by omega : 1+2 ≤ r.b)
  obtain ⟨t',u',Z⟩ := edge.first_entry (by omega) hx cut (by omega : 0+2 ≤ r.b)
  have tr := edge.block_trace (by omega) (by omega) E Z facts.reverse facts.width
  have pair : LastPair F e d0 h Y x k N T W t u t' u' :=
    ⟨hr,covered,edge,phase,facts,ready,E,Z,tr,miss⟩
  exact pair.impossible hx entry

end Classification.General.Physical
