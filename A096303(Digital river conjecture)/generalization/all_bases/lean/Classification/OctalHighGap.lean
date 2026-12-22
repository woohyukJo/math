import Classification.OctalRemaining
import Classification.OctalHighBase
import Classification.OctalHighRaise

namespace Classification.Octal.High
open Ascend Envelope

theorem all {m : Nat} (hm : 3≤m) : Claim m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases lo : 3≤m
    · exact raise lo (ih lo)
    rw [show m+1=3 by omega]
    exact base

theorem jump {h x : Nat} (hh : 80≤h) (near : 6*8^(h-3)≤x+35*(h-2))
    (tag : Tagged 2 3 0 0 x) :
    ∃ j y, j≤3*8^(h-1) ∧ 8^h≤y ∧ Path 3 0 x j y := by
  have g := finalLeg (by omega : 4≤h-3) (all (by omega)) (all (by omega))
    (allowance (by omega) (by rw [show h-3+1=h-2 by omega];exact near)) tag
  rw [show h-3+2=h-1 by omega,Nat.sub_add_cancel (by omega : 3≤h)] at g
  exact g

end Classification.Octal.High

namespace Classification.Octal.GateBound
open Clock Envelope
variable {h u r : Nat} {w : Int}

theorem highAtTwo (hh : 80≤h) (s : Scene h 2 3 u)
    (p : Run O h 5 u (2*8^(h-1)) r w)
    (high : ((6*8^(h-3):Nat):Int)≤w+((35*(h-2):Nat):Int)) :
    ∃ k, 2*8^(h-1)≤k ∧ k<5*8^(h-1) ∧ RepeatAt h 5 u k := by
  let Q := 8^(h-1)
  have big : 300*(h-3)+600<8^(h-3) := Reverse.growth O _ (by omega)
  have pos : 0≤w := by omega
  have run : Run O h 5 u (2*Q) r w.toNat := by rw [Int.toNat_of_nonneg pos];exact p
  have small : w<((8^h:Nat):Int) := runHigh O (fits O s.setup) p
  have tag := runTag s p pos
  have lab : Tagged 2 3 0 0 w.toNat := by
    have g : Envelope.phase 5 0 (2*Q) w.toNat=Envelope.phase 3 0 0 w.toNat := by
      have : Q%7=1 := power _
      unfold Envelope.phase;omega
    unfold Tagged
    rw [← g];exact tag
  obtain ⟨j,y,lim,top,path⟩ := High.jump hh (by omega) lab
  have e : 3+O.s (2*Q)=5+O.s 0 := by rw [Early.pref 2 (h-1),O.small 2 (by decide),O.s_zero]
  have clk (t : Nat) (lt : t<3*8^(h-1)) : O.s (2*Q+t)=O.s (2*Q)+O.s t := by
    rw [Early.pref 2 (h-1)]
    exact Early.prefixRoom (p:=2) (m:=h-1) (t:=t) (by rw [show 8-2%8=6 by decide];omega)
  obtain ⟨k,z,time,hit,t⟩ := Speed.translate e clk
    (by intro _ _;simp only [Nat.zero_add,O.s_zero]) path lim top
  rw [Nat.zero_add] at t hit
  have pow : 8^h=8*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  change k≤2*Q+3*Q at time
  obtain ⟨l,b,left,bigOutput,q,rep⟩ := GateBound.truncate s run t (by omega) hit
  have order := q.order
  have step : 2*Q≤l := by
    by_cases short : 2*Q=l+1
    · have same : b=w.toNat := (fromPath q).same short.symm
      omega
    omega
  exact ⟨l,step,by change l<5*Q;omega,rep⟩

/-- No admissible state in the open interval between the two bounds. -/
def SplitAtTwo (h u : Nat) :=
  ∀ r w, Run O h 5 u (2*8^(h-1)) r w →
    w≤((Fifth.entry h : Nat):Int) ∨ ((6*8^(h-3):Nat):Int)≤w+((35*(h-2):Nat):Int)

def GapLaw := ∃ L, ∀ s : Scale second, L≤s.l →
    ∀ u, Entry s 1 3 u → SplitAtTwo s.h u

theorem ofSplit (hh : 80≤h) (s : Scene h 2 3 u) (split : SplitAtTwo h u) :
    FifthAlternative h u := by
  by_cases rep : ∃ i, 2*8^(h-1)≤i ∧ i<8^h ∧ RepeatAt h 5 u i
  · exact .inr rep
  left
  intro r w p
  refine (split r w p).resolve_right (fun high => ?_)
  obtain ⟨i,l,t,d⟩ := highAtTwo hh s p high
  have pow : 8^h=8*8^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  exact rep ⟨i,l,by omega,d⟩

theorem fifthLaw (law : GapLaw) : FifthLaw := by
  obtain ⟨L,g⟩ := law
  obtain ⟨T,b⟩ := eventually
  refine ⟨L+T+O.b^O.B+80,?_⟩
  intro s level u input
  have := scaleSize s
  have ctx : Scene s.h 2 3 u :=
    ⟨.inr rfl,by decide,by omega,⟨by omega,by decide,input.1⟩,input,b _ (by omega)⟩
  exact ofSplit (by omega) ctx (g s (by omega) u input)

theorem fromGap (gap : GapLaw) (three : SideThree) (e : Nat) : ExactCycles 8 7 e :=
  fromRemaining (fifthLaw gap) three e

end Classification.Octal.GateBound
