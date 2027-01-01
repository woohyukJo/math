import Classification.General.RadixRunStop
import Classification.General.HoldGroups
import Classification.General.MatchedCells

/-! Track the raw exponent immediately before a zero-lead test. The exponent at the hold is one larger. The argument uses no finite row membership. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

/-- Adapter to existing comparison lemmas. Each rotation group has an
empty column, used only to preserve the group count. No row certificate
or membership in the small-base tables is assumed. -/
def Orbit.asRow (c : Orbit b) : Obstruction.Row :=
  let slots : Obstruction.Column := List.replicate c.groups []
  ⟨b,c.seed,c.len,0,⟨slots,slots⟩⟩

theorem Orbit.rowGroups (c : Orbit b) : c.asRow.groups=c.groups :=
  List.length_replicate

theorem Orbit.rowGroup (c : Orbit b) (i : Nat) : Matched.Group c.asRow i=c.Group i := by
  unfold Matched.Group Projection.RowLabel Orbit.Group
  rw [c.rowGroups]
  rfl

structure Site (b e h Y x : Nat) (A : Int) (j : Nat) where
  t : Nat
  u : Nat
  i : Nat
  n : Nat
  entry : FirstEntry b e h Y x j A t u
  trace : Chart.Trace b e (b^h) ((b-1)*h) (blockStart (b^h) Y j) x (t+1) n
    (A+j) (Chart.enter (b^h) u)
  before : i<n
  last : LastMarked (BlockMark b e h Y x A) j (t+1+i)

theorem site (edge : BridgeBoundary b e d0 h Y A) (hb : 3≤b)
    (hx : Permitted e x) (someMark : ∃ s, BlockMark b e h Y x A j s) :
    Nonempty (Site b e h Y x A j) := by
  obtain ⟨s,hs⟩ := last_marked (by omega) hx (blockMark_raw edge hb j) someMark
  obtain ⟨_,t,u,n,E,tr,i,hi,rfl,_⟩ := hs.1
  exact ⟨t,u,i,n,E,tr,hi,hs⟩

namespace Site
variable (z : Site b e h Y x A j)

def index (k : Nat) := k+z.t+countAt b h A j z.u z.i
def time := z.t+1+z.i
def Single := ∀ v, BlockMark b e h Y x A j v → v=z.time
def state := stateAt b h A j z.u z.i

theorem normal (edge : BridgeBoundary b e d0 h Y A)
    (phase : (2^k*c.seed+(x+e))%(b-1)=0) :
    Chart.Normal b (A+j) z.state ↑(2^(z.index k+1)*c.seed : Nat) := by
  have val := z.entry.normal_at (r:=c.asRow) edge c.base z.last.1.1 phase z.i
  rw [index,show k+z.t+countAt b h A j z.u z.i+1=k+(z.t+1)+countAt b h A j z.u z.i by omega]
  exact val

theorem hold : Chart.Holds b (b^h) ((b-1)*h) (A+j) z.state :=
  (z.entry.mark_iff z.last.1.1 z.trace z.before).mp z.last.1

theorem single_index (one : z.Single) : z.index k=k+z.t := by
  rw [index,z.entry.count_before_unique z.last.1.1 z.trace z.before one,Nat.add_zero]

theorem next (p : Site b e h Y x A (j+1)) (edge : BridgeBoundary b e d0 h Y A)
    (hb : 3≤b) (limit : Reverse.Bounded b (-A) ((b-1)*h+A.natAbs) B)
    (room : B≤b^h) (large : B≤z.u) (one : z.Single) (k : Nat) :
    z.index k=p.index k+1+b^h := by
  have hj := p.last.1.1
  have tr := edge.block_trace hb (by omega : j+2≤b) p.entry z.entry limit room
  rcases tr.exit_cases edge hb (by omega) room with ⟨clock,_⟩|⟨_,_,small⟩
  · have hi : p.i<z.t-p.t := by
      by_cases inside : p.i<z.t-p.t
      · exact inside
      have bad := (p.trace.valid (z.t-p.t) (by have := p.before;omega)).in_block
      rw [tr.exit] at bad;omega
    have count := p.entry.count_after_last hj tr.trace hi p.last
    have ticks : (stateAt b h A (j+1) p.u (z.t-p.t)).clock+
        countAt b h A (j+1) p.u (z.t-p.t)=z.t-p.t := by
      simpa only [Chart.enter,Nat.zero_add] using
        Chart.run_clock b (b^h) ((b-1)*h) (A+↑(j+1)) (Chart.enter (b^h) p.u) (z.t-p.t)
    change (stateAt b h A (j+1) p.u (z.t-p.t)).clock=b^h at clock
    have := tr.earlier
    rw [z.single_index one,index];omega
  omega
end Site

end Classification.General.Radix
