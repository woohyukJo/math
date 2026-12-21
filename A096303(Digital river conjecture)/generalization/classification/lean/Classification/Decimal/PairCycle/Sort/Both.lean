import Classification.Decimal.PairCycle.Sort.One
import Classification.Decimal.PairCycle.Sort.First
import Classification.Decimal.PairCycle.Sort.Outer
import Classification.Decimal.PairCycle.Sort.FinalStep

namespace Classification.Decimal.PairCycle.Sort
open Clock

variable {h v x : Nat} {w : Int} {f : Nat → Nat}

theorem entrance (s : Scale h f) (lo : v≤10^h+9*h+7)
    (phase : v%9=3 ∨ v%9=6) (sep : v%9=3 → v≤11*h ∨ 10^(h-1)≤v) :
    Arrive h f 0 ((10^h:Nat)-1-(v:Int)) := by
  let p := 9-v%9
  have g : State h f 1 p 0 ((10^h:Nat)-1-(v:Int)) := by
    have := s.low (10^h-1-0)
    have pos : 0<10^h := D.pow_pos _
    refine ⟨by decide,Nat.zero_le _,by omega,by omega,by intro;omega,?_⟩
    have := power h
    unfold Signed p;rw [if_pos (by decide : 0%2=0)];omega
  exact one s g (fun e => sep (by unfold p at e;omega))

theorem align (s : Scale h f) (lo : v≤10^h+9*h+7)
    (phase : v%9=3 ∨ v%9=6) (sep : v%9=3 → v≤11*h ∨ 10^(h-1)≤v)
    (hit : D.Reaches (10^h-9*h-2) x (10*10^(h+h)+v)) :
    ∃ z, State h f 0 3 (10^h) z ∧ z.toNat≤floor h ∧
      D.Reaches (10^h-9*h-2) x (loc h (10^h-1) (-1-z)) := by
  obtain ⟨p,w,a,r,b⟩ := entrance s lo phase sep
  obtain ⟨z,g,t,cap⟩ := zero s (switch s a) b
  unfold Walk at r t
  rw [boundaryPoint (by decide : 1≤1) a.top (by decide)] at r
  have start : point h 1 0 ((10^h:Nat)-1-(v:Int))=10*10^(h+h)+v := by
    rw [point,show 11-1=10 by decide]
    exact congrArg _ (Clock.start D h v)
  rw [start] at r
  refine ⟨z,g,cap,?_⟩
  rw [← startLoc g.top]
  exact D.reachTrans hit (D.reachTrans r t)

theorem sorted : ∃ L, ∀ h≥L, ∀ f, Scale h f → ∀ x≤9*10^(h+h),
    ((x+(10^h-9*h-2))%9=3 ∨ (x+(10^h-9*h-2))%9=6) →
    ∃ z, State h f 0 3 (10^h) z ∧ z.toNat≤floor h ∧
      D.Reaches (10^h-9*h-2) x (loc h (10^h-1) (-1-z)) := by
  obtain ⟨L,g⟩ := first
  refine ⟨L,?_⟩
  intro h hh f s x hx lab
  obtain ⟨v,a,b,c,hit⟩ := g h hh x hx lab
  exact align s a b c hit

end Classification.Decimal.PairCycle.Sort
