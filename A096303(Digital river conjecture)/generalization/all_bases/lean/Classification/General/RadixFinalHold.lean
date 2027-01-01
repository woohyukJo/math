import Classification.General.RadixEnd

/-! A missed terminal entrance forces a hold after the first short cell. The delay makes it unique, while the left barrier puts it in that cell. -/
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

def FirstDelay (c : Orbit b) (plan : Plan) (A : Int) (h : Nat) :=
  ∀ i<c.groups, SiteTiming.Delay b (A+↑(1:Nat)) (c.Group i) (plan.right 1 i)
    (plan.deadline c A 1 i) h (h^3+1)

theorem final_hold (a : Ready c plan A h M) (kit : DelayPlan b L I W A (AllPhases c.asRow))
    (large : delayCutoff b L≤h) (hh : 24≤h) (edge : BridgeBoundary b e d0 h Y A)
    (phase : (2^k*c.seed+(x+e))%(b-1)=0) (hx : Permitted e x)
    (one : FirstEntry b e h Y x 1 A t u) (zero : FirstEntry b e h Y x 0 A t' u')
    (narrow : plan.left 1 (incoming c k t)≤1) (delay : FirstDelay c plan A h)
    (ok : plan.early b h 1 (incoming c k t) u ∨ plan.near b h M 1 (incoming c k t) u) :
    FreshMark b e h Y x A := by
  have hb := kit.base
  apply Classical.byContradiction;intro miss
  obtain ⟨_,wide,far⟩ := outside_zero a kit large hh edge phase zero miss
  obtain ⟨v,w,past⟩ := later_one a kit large hh edge phase one zero miss
  obtain ⟨z⟩ := site edge c.base hx (j:=1) ⟨v,w⟩
  have clock : InTime plan c k z := by
    have law : Late c ((z.index k+2)%c.groups) (plan.floor ((z.index k+2)%c.groups)) h M :=
      a.late _ (Nat.mod_lt _ c.positive)
    apply z.on_time edge a.height phase a.reverse a.room law _ (by decide) zero wide far
    rw [Plan.deadline,z.following];omega
  obtain ⟨single,notNear⟩ := z.rejected a edge phase clock (delay _ (Nat.mod_lt _ c.positive))
  obtain ⟨eqt,equ⟩ := one.unique z.entry
  subst t u
  have early := ok.resolve_right notNear
  unfold Plan.early at early
  have le := Nat.mul_le_mul_right (b^(h-1)) (Nat.mul_le_mul_left 2 narrow)
  obtain ⟨i,time,small,first⟩ := LeftLaunch.first_hold (A:=A+↑(1:Nat)) hb hh
    (Nat.le_refl 1) (by omega)
    (by have := kit.high;omega) (u:=z.u) (by omega)
  have before := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) (Nat.sub_le h 1))
  have hit := z.entry.mark_of_early_hold edge c.base (by omega) a.reverse
    (Nat.le_refl _) a.room before first.hit
  have same := (single v w).trans (single _ hit).symm
  rw [same,Nat.add_sub_cancel_left] at past
  have exactClock : (stateAt b h A 1 z.u i).clock=i := first.clock i (Nat.le_refl _)
  omega

end Classification.General.Radix
