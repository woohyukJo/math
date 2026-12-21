import Classification.OctalEarlyInduction
import Classification.OctalThreeQuiet
import Classification.OctalFirstQuiet

namespace Classification.Octal.Early
open Ascend Envelope

theorem fromNear {m x : Nat} (hm : 62≤m) (near : 8^m≤x+14*(m+2))
    (tag : Tagged 1 3 0 0 x) :
    ∃ j y, j≤2*8^(m+1) ∧ 8^(m+2)≤y ∧ Path 3 0 x j y := by
  obtain ⟨i,v,t,b,r⟩ := nearStart hm near tag
  obtain ⟨j,w,since,t1,up,g⟩ := legCopy (p:=1) (q:=8) (by omega : 4≤m)
    (by decide) (all (by omega)) (by rw [Nat.one_mul];exact t) (by simp)
    b ((fromPath r).tagged tag)
  have path := r.trans g
  obtain ⟨z,high,hold⟩ := legOne (p:=4) (q:=16) (by omega : 4≤m)
    (by decide) t1 (by simp) up ((fromPath path).tagged tag)
  change 19*8^m≤z at high
  change Path 3 j w (8*8^m) z at hold
  have p := path.trans hold
  have e : 8^(m+1)=8*8^m := Nat.pow_succ'
  rw [show 8*8^m=1*8^(m+1) by rw [e,Nat.one_mul]] at p
  obtain ⟨k,y,lim,top,q⟩ := quick (p:=1) (q:=2) (by omega : 4≤m+1)
    (by decide) (by omega : 2*8^(m+1)≤z) ((fromPath p).tagged tag)
  rw [show 8^(m+2)=8*8^(m+1) from Nat.pow_succ']
  exact ⟨k,y,lim,top,p.trans q⟩

theorem jump {h : Nat} (hh : 64≤h) : GateBound.JumpEarly h := by
  intro x _ near tag
  have g := fromNear (x:=x) (by omega : 62≤h-2) (by rw [Nat.sub_add_cancel (by omega : 2≤h)];exact near) tag
  rw [show h-2+1=h-1 by omega,Nat.sub_add_cancel (by omega : 2≤h)] at g
  exact g

end Classification.Octal.Early

namespace Classification.Octal.GateBound
open Clock

/-- Separate the two local tasks attached to each physical label. -/
def SideOne := ∃ L, ∀ s : Scale second, L≤s.l →
    FourthDelay s.h ∧ ∀ u v, Entry s 1 3 u → Transfer s 1 2 u v → FourthInput s.h v

def SideThree := ∃ L, ∀ s : Scale first, L≤s.l →
    ThirdDelay s.h ∧ ∀ u, Entry s 3 3 u → SplitAtQ s.h u

theorem quietOne (one : SideOne) : NoMiddleRepeats second 1 := by
  obtain ⟨L,g⟩ := one
  obtain ⟨T,b⟩ := eventually
  refine ⟨L+T+O.b^O.B+74,?_⟩
  intro s level u v input t
  have := scaleSize s
  have ready : Admits O 7 octLabel 1 s.h 4 v := t.2
  have ctx : Scene s.h 2 2 v :=
    ⟨.inr rfl,by decide,by omega,⟨by omega,by decide,ready.1⟩,ready,b _ (by omega)⟩
  have data := g s (by omega)
  exact fourthQuiet ctx (by omega) data.1 (data.2 u v input t)

theorem quietThree (three : SideThree) : NoMiddleRepeats first 3 := by
  obtain ⟨L,g⟩ := three
  obtain ⟨T,b⟩ := eventually
  obtain ⟨U,sp⟩ := sparsity
  obtain ⟨V,tightEnough⟩ := tight
  refine ⟨L+T+U+V+O.b^O.B+74,?_⟩
  intro s level u v input t
  have := scaleSize s
  have ready : Admits O 7 octLabel 3 s.h 3 v := t.2
  have ctx : Scene s.h 1 2 v :=
    ⟨.inl rfl,by decide,by omega,⟨by omega,by decide,ready.1⟩,ready,b _ (by omega)⟩
  have ctx' : Scene s.h 1 3 u :=
    ⟨.inl rfl,by decide,by omega,⟨by omega,by decide,input.1⟩,input,b _ (by omega)⟩
  have data := g s (by omega)
  have quiet := splitQuiet (by omega) ctx' (data.2 u input) (Early.jump (by omega)) data.1
  obtain ⟨n,hit⟩ := t.1
  have range := firstQuietTransfer ctx' (by omega) (sp _ (by omega)) (tightEnough _ (by omega))
    quiet hit
  exact threeQuiet ctx (by omega) range data.1

theorem fromSides (one : SideOne) (three : SideThree) (e : Nat) : ExactCycles 8 7 e :=
  fromQuiet (quietOne one) (quietThree three) e

end Classification.Octal.GateBound
