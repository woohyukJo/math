import Classification.General.PostHold

/-!
Uniform version of the passage after the hold. A marked group has
one early coefficient and one endpoint alternative. The time offset
q and the loss l add up exactly to the required left width.
-/
namespace Classification.General.Physical

open FiniteEntrance Launch GroupTiming SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data} {F : Data r D}
  {e d0 h Y x k N j s i g t u t' u' H m : Nat}

def postWidth (D : Requests.Data) (g : Nat) := D.width[g]?.getD 0

def MarkedExit (r : Obstruction.Row) (D : Requests.Data) (g : Nat) : Prop :=
  ∃ a : Int, localFloor D g ≤ a ∧ a ≤ D.C ∧
    Early r.b a (Matched.Group r g) ∧
    SplitEnds r g a (postWidth D g) (a-localFloor D g).toNat

/-- Sufficient information to delete the last-hold label at a site.
The first width is read on the group after the hold. -/
def OutputTests (F : Data r D) : Prop :=
  ∀ j, 2 ≤ j → j ≤ r.J → ∀ i < r.groups, ¬ F.bad j i →
    let g := Obstruction.nextGroup r.table i
    MarkedExit r D g ∧ (D.C+j-localFloor D g).toNat ≤ F.left (j-1) g ∧
      postWidth D g ≤ launch r D (j-1) g (F.unit g)

def OutputReady (r : Obstruction.Row) (D : Requests.Data) (h N g : Nat) : Prop :=
  ∃ (a : Int) (I M K : Nat), localFloor D g ≤ a ∧ a ≤ D.C ∧
    Kit r.b (h-1) I M a (Matched.Group r g) ∧
    K ≤ N ∧ ∀ n, 2 ≤ n → n < r.b →
      SplitAt r g a h n (postWidth D g) (a-localFloor D g).toNat K

theorem MarkedExit.ready (exit : MarkedExit r D g) (hr : r ∈ Obstruction.rows) :
    ∃ B, ∀ h ≥ B, ∀ N ≥ B, OutputReady r D h N g := by
  obtain ⟨a,lo,hi,early,K,H,ends⟩ := exit
  obtain ⟨I,M,L,kits⟩ := early.kits (Obstruction.row_radix hr).1 (p₀:=8)
    (fun p hp => Matched.rotates_group hr hp g)
  exact ⟨K+H+L+1,fun h hh N hn =>
    ⟨a,I,M,K,lo,hi,kits (h-1) (by omega),by omega,ends h (by omega)⟩⟩

theorem all_outputs (hr : r ∈ Obstruction.rows) (D : Requests.Data) :
    ∃ B, ∀ h ≥ B, ∀ N ≥ B, ∀ g < r.groups, MarkedExit r D g → OutputReady r D h N g := by
  have one (g : Fin r.groups) :
      ∃ L, ∀ h ≥ L, ∀ N ≥ L, MarkedExit r D g.val → OutputReady r D h N g.val := by
    by_cases mark : MarkedExit r D g.val
    · obtain ⟨L,ready⟩ := mark.ready hr
      exact ⟨L,fun h hh N hn _ => ready h hh N hn⟩
    exact ⟨0,fun _ _ _ _ bad => (mark bad).elim⟩
  obtain ⟨B,cap⟩ := fin_bound (fun g => Classical.choose (one g))
  refine ⟨B,?_⟩
  intro h hh N hn g hg
  exact Classical.choose_spec (one ⟨g,hg⟩) h (Nat.le_trans (cap _) hh)
    N (Nat.le_trans (cap _) hn)

/-- The number of whole time cells allowed before launch never
uses the last two cells. This includes the largest checked block. -/
theorem post_room (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (hg : g < r.groups) (hj : j ≤ r.J) :
    (D.C+j-localFloor D g).toNat + 2 ≤ r.b ∧
      (Reverse.margin r.b : Int) ≤ localFloor D g + ↑(r.b-2 : Nat) := by
  have low := min_le_floor covered hg
  have base := (Obstruction.row_radix hr).1
  have bounds := covered.shape.2.2.2.2.2.2.2.2
  unfold Reverse.margin
  omega

theorem OutputReady.arrival (ready : OutputReady r D h N g)
    (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hh : 9 ≤ h) (hj : j+1 ≤ r.J)
    (large : D.C.natAbs+r.b ≤ h)
    (phase : (2^k*r.x+(x+e))%(r.b-1) = 0)
    (E : FirstEntry r.b e h Y x (j+1) D.C t u)
    (Z : FirstEntry r.b e h Y x j D.C t' u')
    (tr : BlockTrace r.b e h Y x j t u t' u' (smallWidth r.b h) D.C)
    (room : smallWidth r.b h ≤ r.b^h)
    (last : LastMarked (BlockMark r.b e h Y x D.C) (j+1) s)
    (tag : GroupAt r e h Y x k D.C (j+1) s i)
    (group : g = Obstruction.nextGroup r.table i)
    (left : (D.C+↑(j+1 : Nat)-localFloor D g).toNat ≤ F.left j g)
    (right : postWidth D g ≤ launch r D j g (F.unit g)) : Entry F e h Y x k N j := by
  obtain ⟨a,I,M,K,lo,hi,kit,cost,ends⟩ := ready
  have hg : g < r.groups := group.symm ▸ Nat.mod_lt _ (Obstruction.row_groups hr).1
  obtain ⟨time,margin⟩ := post_room hr covered hg hj
  have space := row_preceding hr
  let q := (D.C+↑(j+1 : Nat)-a).toNat
  have offset : D.C+↑(j+1 : Nat) = a+q := by unfold q; omega
  have pos : 1 ≤ q := by omega
  have fit : q+2 ≤ r.b := by omega
  have split : SplitAt r g a h (r.b-q) (postWidth D g) (a-localFloor D g).toNat K :=
    ends _ (by omega) (by omega)
  exact entry_after_hold hr edge hh (by omega) large phase E Z tr room last tag group
    offset pos (by omega) (by omega) kit (by omega) split cost (by omega) right

theorem OutputTests.filter (tests : OutputTests F) (hr : r ∈ Obstruction.rows)
    (covered : Requests.Covered r D)
    (ready : ∀ g < r.groups, MarkedExit r D g → OutputReady r D h N g)
    (edge : BridgeBoundary r.b e d0 h Y D.C) (hh : 9 ≤ h) (large : D.C.natAbs+r.b ≤ h)
    (hx : Permitted e x) (cut : entryCutoff r.b d0 x D.C < h)
    (phase : (2^k*r.x+(x+e))%(r.b-1) = 0)
    (limit : Reverse.Bounded r.b (-D.C) ((r.b-1)*h+D.C.natAbs) (smallWidth r.b h))
    (room : smallWidth r.b h ≤ r.b^h) :
    HoldTest F e h Y x k N := by
  rintro (_|j) s i hj hi miss last tag _ _
  · omega
  apply Classical.byContradiction
  intro good
  obtain ⟨marked,left,right⟩ := tests _ hj hi _ (tag.lt hr) good
  have hg : Obstruction.nextGroup r.table i < r.groups := Nat.mod_lt _ (Obstruction.row_groups hr).1
  have hb := (Obstruction.row_radix hr).1
  have space := row_preceding hr
  obtain ⟨t,u,E⟩ := tag.entry
  obtain ⟨t',u',Z⟩ := edge.first_entry (by omega) hx cut (by omega : j+2 ≤ r.b)
  have tr := edge.block_trace (by omega) (by omega) E Z limit room
  exact miss ((ready _ hg marked).arrival hr covered edge hh hi large phase E Z tr room
    last tag rfl left right)

/-- No special choice of heights is needed in the post-hold route.
Use the progression of step one, independently of the two paths. -/
theorem OutputTests.placements (tests : OutputTests F) (hr : r ∈ Obstruction.rows)
    (covered : Requests.Covered r D) (e m : Nat) :
    PlacementTests F e m := by
  left
  intro x y pair k _ phase n
  have other : (2^k*r.x+(y+e))%(r.b-1) = 0 := by
    rw [← Nat.add_mod_mod, ← pair.equal, Nat.add_mod_mod, phase]
  obtain ⟨B,all⟩ := all_outputs hr D
  have hb := (Obstruction.row_radix hr).1
  obtain ⟨R,rev⟩ := eventual_reverse_bounds (by omega : 3 ≤ r.b) D.C (k:=1) (by decide)
  refine ⟨B+n,by omega,1,0,by decide,?_⟩
  intro d _
  refine ⟨B+R+9+D.C.natAbs+r.b+entryCutoff r.b d x D.C+entryCutoff r.b d y D.C,?_⟩
  intro h Y hh _ edge
  have both := rev h (by omega)
  rw [Nat.div_one] at both
  have ready := all h (by omega) (B+n) (by omega)
  exact ⟨tests.filter hr covered ready edge (by omega) (by omega) pair.left (by omega)
      phase both.1 both.2,
    tests.filter hr covered ready edge (by omega) (by omega) pair.right (by omega)
      other both.1 both.2⟩

end Classification.General.Physical
