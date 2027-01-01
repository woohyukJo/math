import Classification.General.RadixReady

/-! Four local physical estimates suffice. The upper clock, uniqueness, phase order and propagation of a missed entrance are proved here. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {D₀ : Nat}

def Beyond (b e h Y x : Nat) (A : Int) (j s : Nat) :=
  ∀ t u, FirstEntry b e h Y x j A t u →
    (if j=2 then 1 else j)*b^(h-1)<(stateAt b h A j u (s-(t+1))).clock

theorem Beyond.mono (past : Beyond b e h Y x A j s) (le : s≤t) : Beyond b e h Y x A j t :=
  fun v _ ent => Nat.lt_of_lt_of_le (past _ _ ent)
    (Chart.run_clock_mono _ _ _ _ _ (Nat.sub_le_sub_right le (v+1)))

structure Sweep (c : Orbit b) (plan : Plan) (A : Int) (L g N M e h Y x k T W : Nat) : Prop where
  reach : ∀ j, 2≤j → j≤N+2 → Outside c plan A M e h Y x k (j-1) →
    ∃ t, BlockMark b e h Y x A j t ∧ Beyond b e h Y x A j t
  filter : ∀ j, 3≤j → j≤N+2 → Outside c plan A M e h Y x k (j-1) →
    ∀ z : Site b e h Y x A j, Beyond b e h Y x A j z.time → InTime plan c k z →
      Price.Miss c L g (z.index k%c.groups)
  left : ∀ j, 2≤j → j<N+2 → ∀ t u, FirstEntry b e h Y x j A t u →
    plan.early b h j (incoming c k t) u →
    ∃ s, BlockMark b e h Y x A j s ∧ ¬Beyond b e h Y x A j s
  finish : ∀ t u, FirstEntry b e h Y x 1 A t u →
    plan.early b h 1 (incoming c k t) u ∨ plan.near b h M 1 (incoming c k t) u →
    EarlyHit b e (b^h) Y T W x

namespace Sweep
variable (a : Sweep c plan A L g N M e h Y x k T W)
include a

theorem after (lo : 2≤j) (hi : j≤N+2) (miss : Outside c plan A M e h Y x k (j-1))
    (z : Site b e h Y x A j) : Beyond b e h Y x A j z.time := by
  obtain ⟨_,mark,past⟩ := a.reach _ lo hi miss
  exact past.mono (z.last.2 _ mark)

theorem passage (facts : Price.Facts c L g)
    (ready : Ready c plan A h M) (delays : Delays c plan A L g N h)
    (edge : BridgeBoundary b e d0 h Y A) (hx : Permitted e x) (cut : entryCutoff b d0 x A<h)
    (phase : (2^k*c.seed+(x+e))%(b-1)=0) :
    Passage c (Price.marked c L g) L N e h Y x k A T W := by
  have base := c.base
  refine ⟨(b-1)*h+h,Outside c plan A M e h Y x k,
    ⟨hx,ready.radix,ready.reverse,ready.room,?_,?_,?_⟩,?_⟩
  · intro j lo hi miss
    obtain ⟨t,w,_⟩ := a.reach _ lo hi miss
    exact ⟨t,w⟩
  · intro j lo hi miss z
    exact facts.tested (Nat.mod_lt _ c.positive) (a.filter j lo hi miss z
      (a.after (by omega) hi miss z) (ready.on_time edge phase (by omega) miss z))
  · intro j lo hi miss z seq
    have timely := ready.on_time edge phase (by omega) miss z
    obtain ⟨single,far⟩ := z.rejected ready edge phase timely (by
      rw [z.pre_group];exact delays j lo hi _ (Nat.mod_lt _ c.positive) seq.survives)
    have late := a.after lo (Nat.le_of_lt hi) miss z
    have left : ¬plan.early b h j (incoming c k z.t) z.u := by
      intro small
      obtain ⟨s,w,past⟩ := a.left j lo hi z.t z.u z.entry small
      exact past ((single s w).symm ▸ late)
    exact ⟨single,Nat.le_of_not_gt (fun lt => left (plan.small base lt _ _)),
      z.t,z.u,z.entry,left,far⟩
  intro done
  obtain ⟨t,u,ent⟩ := edge.first_entry (by omega) hx cut (by omega : 1+2≤b)
  apply a.finish t u ent
  exact Classical.byContradiction fun bad =>
    done ⟨t,u,ent,fun l => bad (.inl l),fun r => bad (.inr r)⟩
end Sweep

end Classification.General.Radix
