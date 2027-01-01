import Classification.General.RadixGate

/-! The incoming ordinary portion ends one clock after the input of the last hold. Its overshoot is the actual reset depth, also used in the outgoing portion. -/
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

def Approach (c : Orbit b) (A : Int) (h j i T w : Nat) :=
  ∃ lo f p, PortionHit b (A+j) (b^h) lo (T+1) f (b^h-(T+1)) w ∧
    c.Group i p ∧ PortionPhase b (A+j) lo (T+1) f p ∧ (lo=0 ∨ f lo≤b*h)

namespace Site
variable (z : Site b e h Y x A j)

def gain := (stateAt b h A j z.u (z.i+1)).depth.toNat

theorem approach (edge : BridgeBoundary b e d0 h Y A) (large : A.natAbs+b≤h)
    (phase : (2^k*c.seed+(x+e))%(b-1)=0) :
    Approach c A h j (z.group c k) z.state.clock z.gain := by
  have base := c.base
  obtain ⟨_,law,_⟩ := edge.chart base z.last.1.1
  have nonneg := (law.reset (z.trace.valid z.i z.before).upper z.hold).1
  obtain ⟨s,tail⟩ := z.trace.positive_tail law z.before nonneg
  have first := tail.first_hit z.trace z.before z.hold
  have norm := z.entry.normal_at (r:=c.asRow) edge base z.last.1.1 phase s
  have count : countAt b h A j z.u z.i=countAt b h A j z.u s :=
    Chart.count_constant tail.le tail.plain
  let exp := k+(z.t+1)+countAt b h A j z.u s
  have ok : c.Group (z.group c k) ↑(2^exp*c.seed:Nat) :=
    ⟨exp,by rw [group,index,count];congr 1;unfold exp;omega,rfl⟩
  refine ⟨_,_,_,first,ok,first.portion.phase (by omega) ?_,?_⟩
  · rw [tail.input (Nat.le_refl _) tail.le,
      Int.toNat_of_nonneg (tail.above s (Nat.le_refl _) tail.le)]
    exact norm
  rcases tail.start with start|height
  · subst s;exact .inl rfl
  right
  rw [tail.input (Nat.le_refl _) tail.le]
  have := Radix.reset z.last.1.1 large
  omega

theorem time_lt : z.state.clock<b^h := (z.trace.valid z.i z.before).clock_lt

theorem bounds (edge : BridgeBoundary b e d0 h Y A) (base : 3≤b) :
    z.gain≤(b-1)*h+(A+j).natAbs := by
  obtain ⟨_,law,_⟩ := edge.chart base z.last.1.1
  have := (law.reset (z.trace.valid z.i z.before).upper z.hold).2.2.2.2
  rw [gain,stateAt,Chart.run];omega
end Site

end Classification.General.Radix
