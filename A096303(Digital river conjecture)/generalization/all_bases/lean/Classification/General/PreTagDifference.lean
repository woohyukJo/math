import Classification.General.PreTagOffset

/-! At local clock two the longer lead has landed strictly to the
left of the movable field. The shorter lead, including a miss, has
landed strictly to the right. These offsets are fixed before the
number of trailing zeros is chosen. -/
namespace Classification.General.PreTag
open PreTerminal

variable {b a K m w E R U : Nat} {c : Mark}

def Left (b a w R U : Nat) (c : Mark) (f : Nat) : Prop :=
  ∀ {k X : Nat} {x : Nat → Nat}, Packed b k w R U X → Window b a k c x →
    x (T b k+2)+f=Y b k+X

def Right (b a w R U : Nat) (c : Mark) (j : Nat) : Prop :=
  ∀ {k X : Nat} {x : Nat → Nat}, Packed b k w R U X → Window b a k c x →
    x (T b k+2)=Y b k+X+j

namespace Scale
variable (s : Scale b a K m w E R U)
include s

theorem left (early : c.lead=K) (hit : c.miss=0) (size : F b c.gain ≤ E) :
    ∃ f, E < f ∧ f < b^w ∧ Left b a w R U c f := by
  have ord := s.order
  obtain ⟨d,upper,lower,small,law⟩ := s.hitFormula hit (by omega) (by omega) size
  rw [early] at upper lower
  have := s.digit small
  have := s.wide
  have := s.room
  have := s.place
  have := s.fit
  have := s.limits
  have high := Nat.mul_le_mul_right R (by omega : m+1 ≤ K)
  rw [Nat.succ_mul m] at high
  have total : F b d=d+digits b d := rfl
  let f := F b d+3-(U+(b-1)+a)
  refine ⟨f,by unfold f; omega,by unfold f; omega,?_⟩
  intro k X x pack path
  have := law pack path
  unfold f
  omega

private theorem rightHit (late : c.lead=m) (pos : 0 < c.lead) (hit : c.miss=0)
    (size : F b c.gain ≤ E) : ∃ j, j < b^w ∧ Right b a w R U c j := by
  have ord := s.order
  obtain ⟨d,upper,lower,small,law⟩ := s.hitFormula hit pos (by omega) size
  rw [late] at upper lower
  have := s.digit small
  have := s.wide
  have := s.room
  have := s.place
  have := s.fit
  have := s.limits
  have total : F b d=d+digits b d := rfl
  let j := U+(b-1)+a-(F b d+3)
  refine ⟨j,by unfold j; omega,?_⟩
  intro k X x pack path
  have := law pack path
  unfold j
  omega

private theorem rightMiss (late : c.lead=0) (gain : c.gain=0) (pos : 1 ≤ c.miss)
    (size : F b (c.miss-1) ≤ E) : ∃ j, j < b^w ∧ Right b a w R U c j := by
  have := s.wide
  have := s.room
  have := s.fit
  have := s.limits
  let t := U+(b-1)+a-(F b (c.miss-1)+2)
  have init : t+(F b (c.miss-1)+2)=U+(b-1)+a := by unfold t; omega
  have fit : t < b^w := by omega
  have := s.digit fit
  let j := 2*R+F b t+a-1
  have total : F b t=t+digits b t := rfl
  refine ⟨j,by unfold j; omega,?_⟩
  intro k X x pack path
  have := pack.height
  have large := pack.large
  have input := path.missed (u:=c.miss-1) (v:=X+t) s.hb late gain
    (by omega) (by unfold F at size; omega) (by omega)
  have step := path.positive (i:=1) s.base (by decide) input (by omega)
  rw [show T b k+1+1=T b k+2 by omega,pack.split _ fit] at step
  unfold j
  omega

theorem right (late : c.lead=m) (kind : c.miss=0 ∨ (c.lead=0 ∧ c.gain=0))
    (nz : ¬ Zero c) (gain : F b c.gain ≤ E) (miss : F b (c.miss-1) ≤ E) :
    ∃ j, j < b^w ∧ Right b a w R U c j := by
  unfold Zero at nz
  by_cases pos : 0 < c.lead
  · exact s.rightHit late pos (by omega) gain
  exact s.rightMiss (by omega) (by omega) (by omega) miss

end Scale
end Classification.General.PreTag
