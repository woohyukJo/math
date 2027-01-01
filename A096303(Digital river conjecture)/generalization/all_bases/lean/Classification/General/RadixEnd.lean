import Classification.General.RadixForce
import Classification.General.ZeroAfter

/-! The narrow first width suffices in the unrestricted-base argument. A missed fresh hold in block zero would force a hold strictly beyond the first short cell in block one. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {D₀ : Nat}

open Classification.General.Launch Physical
variable {I : Nat}

variable {t' u' : Nat}

theorem outside_zero (a : Ready c plan A h M) (kit : DelayPlan b L I W A (AllPhases c.asRow))
    (large : delayCutoff b L≤h) (hh : 24≤h) (edge : BridgeBoundary b e d0 h Y A)
    (phase : (2^k*c.seed+(x+e))%(b-1)=0) (zero : FirstEntry b e h Y x 0 A t u)
    (miss : ¬FreshMark b e h Y x A) :
    3*((b-1)*h)<2*u ∧ (b-1)*h+h≤u ∧ u+1+M*h<b^h := by
  have order := cutoff_order large
  have beyond : 3*((b-1)*h)<2*u := by
    apply Nat.lt_of_not_ge;intro early
    exact miss (zero.narrow_fresh (r:=c.asRow) edge phase a.reverse a.room
      (kit.kits h (by omega)) hh kit.high early)
  have := Nat.mul_le_mul_right h (by have := c.base;omega : 2≤b-1)
  refine ⟨beyond,by omega,?_⟩
  apply Nat.lt_of_not_ge;intro near
  have le : M*h≤Projection.square h := Nat.mul_le_mul_right h a.size
  exact miss (zero.zero_fresh (r:=c.asRow) edge phase (kit.kits h (by omega))
    (by omega : b^h≤u+1+Projection.square h))

theorem later_one (a : Ready c plan A h M) (kit : DelayPlan b L I W A (AllPhases c.asRow))
    (large : delayCutoff b L≤h) (hh : 24≤h) (edge : BridgeBoundary b e d0 h Y A)
    (phase : (2^k*c.seed+(x+e))%(b-1)=0)
    (one : FirstEntry b e h Y x 1 A t u) (zero : FirstEntry b e h Y x 0 A t' u')
    (miss : ¬FreshMark b e h Y x A) :
    ∃ s, BlockMark b e h Y x A 1 s ∧ b^(h-2)<(stateAt b h A 1 u (s-(t+1))).clock := by
  have base := kit.base
  obtain ⟨wide,out,_⟩ := outside_zero a kit large hh edge phase zero miss
  have tr := edge.block_trace c.base (by omega : 0+2≤b) one zero a.reverse a.room
  apply Classical.byContradiction;intro bad
  have quiet : MarksThrough b e h Y x 1 t u (1*b^(h-2)) A := by
    intro s mark
    rw [Nat.one_mul]
    exact Nat.le_of_not_gt (fun late => bad ⟨s,mark,late⟩)
  have fit : 1*b^(h-2)<b^h := by
    rw [Nat.one_mul]
    exact Nat.pow_lt_pow_of_lt (by omega) (by omega)
  rcases one.free_tail (r:=c.asRow) edge base (by omega : 0+2≤b) phase tr fit quiet with
    tiny|⟨X,run,init,pos,exit⟩
  · exact Nat.not_lt.mpr out tiny
  have stop := kit.full_end large (Nat.le_refl 1) (by decide) X run init pos u' exit
  rw [Nat.mul_zero,Nat.zero_mul] at stop;omega

end Classification.General.Radix
