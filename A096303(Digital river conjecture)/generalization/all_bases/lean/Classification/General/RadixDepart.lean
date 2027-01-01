import Classification.General.RadixBefore

/-! At a full crossing the pre-hold overshoot is the signed launch for the remaining clocks. Its group is the incoming group in the next block. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {t' u' : Nat}
open Chart

def Departure (c : Orbit b) (A : Int) (h j i T w u : Nat) :=
  ∃ X, Classification.General.Launch.Free b h (A+j) (c.Group i) X T (b^h) ∧
    X T=↑w ∧ X (b^h)=(↑(b^h:Nat):Int)-1-u

theorem Site.depart (z : Site b e h Y x A (j+1)) (a : Ready c plan A h M)
    (edge : BridgeBoundary b e d0 h Y A) (phase : (2^k*c.seed+(x+e))%(b-1)=0)
    (next : FirstEntry b e h Y x j A t' u') (big : (b-1)*h+h≤u') :
    incoming c k t'=(z.index k+2)%c.groups ∧
    Departure c A h (j+1) ((z.index k+2)%c.groups) z.state.clock z.gain u' := by
  have base := c.base
  have fit := z.last.1.1
  have tr := edge.block_trace base (by omega : j+2≤b) z.entry next a.reverse a.room
  have hi : z.i<t'-z.t := by
    apply Nat.lt_of_not_ge;intro bad
    have := (z.trace.valid (t'-z.t) (by have := z.before;omega)).in_block
    rw [tr.exit] at this;omega
  have count := z.entry.count_after_last fit tr.trace hi z.last
  have quiet : MarksThrough b e h Y x (j+1) z.t z.u z.state.clock A := by
    intro s mark
    have lt : s-(z.t+1)≤z.i := by have := z.last.2 s mark;omega
    exact run_clock_mono _ _ _ _ _ lt
  obtain ⟨_,S,_⟩ := edge.chart base fit
  have reset' := S.reset (tr.trace.valid z.i hi).upper z.hold
  have later : z.state.clock+countAt b h A (j+1) z.u (t'-z.t)=z.i+1 := by
    rw [state,count,← Nat.add_assoc,state_clock]
  have group : preGroup c.asRow h k A (j+1) z.t z.u (t'-z.t)=(z.index k+2)%c.groups := by
    rw [preGroup,c.rowGroups,index]
    change (k+(z.t+1)+countAt b h A (j+1) z.u (t'-z.t))%c.groups=_
    rw [count];congr 1;omega
  rcases tr.exit_cases edge base (by omega) a.room with ⟨full,depth⟩|tiny
  · change (stateAt b h A (j+1) z.u (t'-z.t)).clock=b^h at full
    have eq := state_clock b h A (j+1) z.u (t'-z.t)
    rw [full] at eq
    constructor
    · have := tr.earlier
      rw [incoming,show k+t'+1=z.index k+2+b^h by unfold index;omega,
        ← Nat.add_mod_mod _ (b^h),Nat.mod_eq_zero_of_dvd (c.factor a.radix),Nat.add_zero]
    have free := z.entry.free_of_count (r:=c.asRow) (allow:=fun i => i=(z.index k+2)%c.groups)
      edge base fit phase full group (z.entry.ordinary_after fit tr.trace quiet)
    unfold Departure
    rw [← c.rowGroup]
    refine ⟨_,free,?_,?_⟩
    · change tailDepth b h A (j+1) z.u (t'-z.t) z.state.clock=↑z.gain
      rw [tailDepth,later,gain]
      exact (Int.toNat_of_nonneg reset'.2.2.1).symm
    change tailDepth b h A (j+1) z.u (t'-z.t) (b^h)=_
    rw [tailDepth,eq];exact depth
  exact False.elim (Nat.not_lt.mpr big tiny.2.2)

end Classification.General.Radix
