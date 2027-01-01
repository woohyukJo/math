import Classification.General.RadixLate

/-! The delay on a surviving group excludes all earlier holds and all negative inputs. In particular a small right-hand entry is impossible. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

theorem reset (small : j<b) (large : A.natAbs+b≤h) : (b-1)*h+(A+j).natAbs≤b*h := by
  have := Int.natAbs_add_le A (j:Int)
  change (A+j).natAbs≤A.natAbs+j at this
  have eq : (b-1)*h+h=b*h := by rw [← Nat.succ_mul,show (b-1).succ=b by omega]
  omega

namespace Site
variable (z : Site b e h Y x A j)

def group (c : Orbit b) (k : Nat) := (z.index k+1)%c.groups

theorem fresh_delay (edge : BridgeBoundary b e d0 h Y A) (height : A.natAbs+b≤h)
    (phase : (2^k*c.seed+(x+e))%(b-1)=0)
    (delay : SiteTiming.Delay b (A+j) (c.Group (z.group c k)) w q h (h^3+1))
    (fresh : Chart.Fresh b (b^h) ((b-1)*h) (w*b^(h-1)+(h^3+1)) (A+j)
      (Chart.enter (b^h) z.u) z.i) :
    q*b^(h-1)+(h^3+1)<z.state.clock+1 := by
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
  refine delay first ?_ ok (first.portion.phase (by omega) ?_)
  · rw [tail.input (Nat.le_refl _) tail.le]
    have cube := Nat.pow_le_pow_right (by omega : 0<h) (by decide : 2≤3)
    rw [Nat.pow_two] at cube
    have := Nat.mul_le_mul_right h (by omega : b≤h)
    have := Radix.reset z.last.1.1 height
    exact tail.small (by omega) fresh
  rw [tail.input (Nat.le_refl _) tail.le,Int.toNat_of_nonneg (tail.above s (Nat.le_refl _) tail.le)]
  exact norm

theorem alone (edge : BridgeBoundary b e d0 h Y A) (height : A.natAbs+b≤h)
    (phase : (2^k*c.seed+(x+e))%(b-1)=0)
    (delay : SiteTiming.Delay b (A+j) (c.Group (z.group c k)) w q h (h^3+1))
    (early : z.state.clock≤q*b^(h-1)+h^3) :
    z.Single ∧ z.u+1+w*b^(h-1)+h^3<b^h ∧ z.state.clock=z.i ∧
      ∀ l<z.i, 0≤(stateAt b h A j z.u l).depth := by
  have absent : ¬Chart.Fresh b (b^h) ((b-1)*h) (w*b^(h-1)+(h^3+1)) (A+j)
      (Chart.enter (b^h) z.u) z.i := by
    intro present
    have := z.fresh_delay edge height phase delay present;omega
  have one : z.Single := by
    intro v mark
    have le := z.last.2 v mark
    obtain ⟨_,_,_,_,entry,_,l,_,ht,hold⟩ := mark
    obtain ⟨et,eu⟩ := entry.unique z.entry
    subst_vars
    apply Nat.le_antisymm le
    apply Nat.le_of_not_gt
    intro bad
    exact absent (.inr ⟨l,by omega,.inl hold⟩)
  refine ⟨one,?_,?_,?_⟩
  · have far : ¬ (Chart.enter (b^h) z.u).depth ≤ ↑(w*b^(h-1)+(h^3+1):Nat) :=
      fun h => absent (.inl h)
    simp only [Chart.enter] at far;omega
  · have count := z.entry.count_before_unique z.last.1.1 z.trace z.before one
    have ticks := Chart.run_clock b (b^h) ((b-1)*h) (A+j) (Chart.enter (b^h) z.u) z.i
    unfold countAt at count
    rw [count,Nat.add_zero] at ticks
    simpa only [state,stateAt,Chart.enter,Nat.zero_add] using ticks
  intro l hl
  exact Int.le_of_not_gt fun h => absent (.inr ⟨l,hl,.inr h⟩)
end Site

end Classification.General.Radix
