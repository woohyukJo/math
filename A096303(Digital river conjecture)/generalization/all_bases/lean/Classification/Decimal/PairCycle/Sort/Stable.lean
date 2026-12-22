import Classification.Decimal.PairCycle.Sort.Both
import Classification.Decimal.PairCycle.Sort.Position

namespace Classification.Decimal.PairCycle.Sort
open Envelope (Track)

def finish (K e : Nat) : Nat → Int → Int
  | 0,y => y
  | t+1,y => finish K e t (tick K e (t+1) y)

structure Stable (h : Nat) (f : Nat → Nat) (t : Nat) (y : Int) : Prop where
  time : t<10^h
  phase : Phase t y
  top : y≤(f t:Int)
  below : y<0 → ∃ i x, x≤floor h ∧ Stamp 3 0 1 i x ∧
    Track 0 1 i x (10^h-1-t) (-1-y).toNat

variable {h t u : Nat} {y z : Int} {f : Nat → Nat}

theorem Stable.band (s : Scale h f) (g : Stable h f t y) :
    -((10^(h/5):Nat):Int)≤y ∧ y≤((11*h:Nat):Int) := by
  have := s.big
  have := s.high t
  have := g.top
  have size := ample s
  by_cases neg : y<0
  · obtain ⟨i,x,hx,tag,path⟩ := g.below neg
    have lim : (-1-y).toNat≤peak h :=
      (longFloor (by omega : 3≤h/10) (by omega : 2*(h/10)+10≤h)
        (.inl rfl) (by omega : 10^h-1-t≤10^h) hx tag path).1
    omega
  omega

theorem Stable.fit (s : Scale h f) (g : Stable h f t y) :
    -((10^h:Nat):Int)≤y ∧ y<((10^h:Nat):Int) := by
  have := g.band s
  have := ample s
  omega

theorem startStable (s : Scale h f) (g : State h f 0 3 (10^h) z) (small : z.toNat≤floor h) :
    Stable h f (10^h-1) (-1-z) := by
  have top := g.endFloor rfl
  have := s.low (10^h-1)
  have pos : 0<10^h := D.pow_pos _
  have tag := g.tag.2
  have even : 2 ∣ 10^h := Nat.dvd_trans (by decide : 2 ∣ 10^1)
    (Nat.pow_dvd_pow 10 (by have := s.big;omega))
  have ph : Phase (10^h-1) (-1-z) := by
    have := power h
    unfold Phase
    rw [if_pos (by omega : 10^h%2=0)] at tag
    rw [if_neg (by omega : ¬(10^h-1)%2=0)]
    omega
  refine ⟨by omega,ph,by omega,?_⟩
  intro neg
  exact ⟨_,_,by omega,stampFinal s.big (by omega) neg ph,.start⟩

theorem Stable.step (s : Scale h f) (g : Stable h f (t+1) y) :
    Stable h f t (tick (9*h) 1 (t+1) y) := by
  let z := tick (9*h) 1 (t+1) y
  have hi := g.time
  have ph : Phase t z := tickPhase (K:=9*h) (e:=1) (t:=t+1) (by omega) (by omega) g.phase
  have lo := s.low t
  have dig : D.s t≤9*h := D.lowDigits _ _ (by change t<10^h;omega)
  by_cases pos : 0≤y
  · have eq : z=y+D.s y.toNat+1-D.s t := by
      unfold z;rw [tick,if_pos pos,Nat.add_sub_cancel]
    have := g.top
    have := s.next t y.toNat (by omega)
    refine ⟨by omega,ph,by change z≤_;omega,?_⟩
    intro neg
    have := ample s
    change z<0 at neg
    exact ⟨_,_,by change (-1-z).toNat≤_;omega,stampFinal s.big (by omega) neg ph,.start⟩
  have eq : z=y+(9*h:Nat)+1-D.s (-1-y).toNat-D.s (t+1) := by
    unfold z;rw [tick,if_neg pos,Nat.add_sub_cancel]
  refine ⟨by omega,ph,by change z≤_;omega,?_⟩
  intro neg
  change z<0 at neg
  obtain ⟨i,x,hx,tag,path⟩ := g.below (by omega)
  have clock : D.s (10^h-1-(t+1))+D.s (t+1)=9*h := D.complement _ _ hi
  refine ⟨i,x,hx,tag,?_⟩
  rw [show 10^h-1-t=10^h-1-(t+1)+1 by omega]
  change Track 0 1 i x _ (-1-z).toNat
  apply Track.step path (by omega)
  have prev := (tag.last path).2
  have next := (stampFinal s.big (by omega) neg ph).2
  rw [show 10^h-1-t=10^h-1-(t+1)+1 by omega] at next
  rw [prev,next]
  split <;> split <;> omega

end Classification.Decimal.PairCycle.Sort
