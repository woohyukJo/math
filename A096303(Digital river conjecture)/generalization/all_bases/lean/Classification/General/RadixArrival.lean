import Classification.General.RadixFresh

/-! A late last hold forces the next entrance near an endpoint. The relevant peak group is two doublings after the inverse-test group. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

namespace Site

theorem arrival (z : Site b e h Y x A (j+1)) (edge : BridgeBoundary b e d0 h Y A)
    (height : A.natAbs+b≤h) (phase : (2^k*c.seed+(x+e))%(b-1)=0)
    (tr : BlockTrace b e h Y x j z.t z.u t u B A) (room : B≤b^h)
    (bound : Late c ((z.index k+2)%c.groups) d h M)
    (price : A+↑(j+1:Nat)-q≤d) (late : q*b^(h-1)+h^3<z.state.clock) :
    u<B ∨ b^h≤u+1+M*h := by
  have base := c.base
  have inside := z.last.1.1
  obtain ⟨_,law,_⟩ := edge.chart base inside
  rcases tr.exit_cases edge base (by omega) room with ⟨endClock,endDepth⟩|⟨_,_,early⟩
  · right
    have hi : z.i<t-z.t := by
      apply Nat.lt_of_not_ge;intro bad
      have := (z.trace.valid (t-z.t) (by have := z.before;omega)).in_block
      rw [tr.exit] at this;omega
    by_cases low : 0≤(stateAt b h A (j+1) z.u (t-z.t)).depth
    · have count := z.entry.count_after_last inside tr.trace hi z.last
      obtain ⟨s,tail⟩ := tr.trace.closed_tail law low
      have after : z.i<s := Nat.lt_of_not_ge fun back => tail.plain z.i back hi z.hold
      have first := tail.small (Radix.reset inside height) (Or.inr ⟨z.i,hi,Or.inl z.hold⟩)
      have stillLate := Nat.lt_of_lt_of_le late
        (Chart.run_clock_mono _ _ _ _ _ (Nat.le_of_lt after))
      have same : countAt b h A (j+1) z.u s=countAt b h A (j+1) z.u (t-z.t) :=
        (Chart.count_constant tail.le tail.plain).symm
      let exp := k+(z.t+1)+countAt b h A (j+1) z.u s
      have marker : exp=z.index k+2 := by unfold exp index;rw [same,count];omega
      have ok : c.Group ((z.index k+2)%c.groups) ↑(2^exp*c.seed:Nat) :=
        ⟨exp,congrArg (fun y => y%c.groups) marker,rfl⟩
      have norm := z.entry.normal_at (r:=c.asRow) edge base inside phase s
      have out := bound.exit price tail stillLate endClock first ok norm
      unfold stateAt at low
      rw [endDepth] at low out
      simp only [Chart.enter] at low out;omega
    unfold stateAt at low
    rw [endDepth] at low
    simp only [Chart.enter] at low;omega
  exact .inl early

theorem on_time (z : Site b e h Y x A j) (edge : BridgeBoundary b e d0 h Y A)
    (height : A.natAbs+b≤h) (phase : (2^k*c.seed+(x+e))%(b-1)=0)
    (limit : Reverse.Bounded b (-A) ((b-1)*h+A.natAbs) B) (room : B≤b^h)
    (bound : Late c ((z.index k+2)%c.groups) d h M) (price : A+j-q≤d)
    (pos : 1≤j) (next : FirstEntry b e h Y x (j-1) A t u)
    (large : B≤u) (far : u+1+M*h<b^h) : z.state.clock≤q*b^(h-1)+h^3 := by
  cases j with
  | zero => omega
  | succ j =>
    have := z.last.1.1
    have tr := edge.block_trace c.base (by omega : j+2≤b) z.entry next limit room
    apply Nat.le_of_not_gt;intro late
    have := z.arrival edge height phase tr room bound price late;omega
end Site

end Classification.General.Radix
