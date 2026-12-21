import Classification.Lag.Power

namespace Classification.Octal.Lag
open Envelope

/-- At the local clock t the required residue is t+1-q-(b-28). -/
def wordCut (b t q x : Nat) := x-(x+b+q+6*(t+1))%7

def wordStep (b t q x : Nat) :=
  max 64 (Cell.ceiling false (wordCut b t q x)+b-(28+Ascend.sum t))

def wordRun (b W : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,x => decide (x≤W)
  | n+1,t,q,x => decide (x<4096) && wordRun b W n (t+1) (2*q%7) (wordStep b t q x)

def wordCheck (b H W : Nat) : Bool :=
  [1,2,4].all fun q => wordRun b W 64 0 q H

/-- H is available only at clock zero. Later entries start at or
    below the fixed floor 64. -/
def WordBound (c d H W : Nat) :=
  ∀ ⦃i j x y⦄, j≤64 → (x≤64 ∨ i=0 ∧ x≤H) → Tagged 2 c d i x →
    Track c d i x j y → y≤4095 ∧ (j=64 → y≤W)

variable {c d b H W i j x y q z : Nat}

private theorem stepBound (balance : b+d=c+28) (time : i<64)
    (le : x≤z) (hi : z<4096) (step : y+O.s i+d≤x+O.s x+c) :
    y≤wordStep b i (phase c d i x) z := by
  let v := wordCut b i (phase c d i x) z
  have g : x≤v ∧ x%7=v%7 := by unfold v wordCut phase;omega
  have lim : v<4096 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
  have bound := Cell.majorant false g.1 lim (fun _ => g.2)
  rw [Ascend.digit time] at step
  change y≤max 64 (Cell.ceiling false v+b-(28+Ascend.sum i))
  omega

/-- Every possible entry phase occurs in a checked schedule because
    multiplication by four inverts doubling modulo seven. -/
private theorem suffixWord (hlo : 64≤H) (test : wordCheck b H W=true)
    (time : i≤64) (lim : q<7) (tag : octLabel q=1) :
    ∃ z, 64≤z ∧ (i=0 → H≤z) ∧ wordRun b W (64-i) i q z=true := by
  induction i generalizing q with
  | zero =>
    rw [wordCheck,List.all_eq_true] at test
    refine ⟨H,hlo,fun _ => Nat.le_refl _,test _ ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold octLabel at tag
    split at tag <;> first | omega | (split at tag <;> omega)
  | succ i ih =>
    let prev := 4*q%7
    have e : 2*prev%7=q := by unfold prev;omega
    have old : octLabel prev=1 := by
      have t := table8.stable ⟨prev,by unfold prev;omega⟩
      change octLabel (2*prev%7)=octLabel prev at t
      rw [e,tag] at t;exact t.symm
    obtain ⟨z,_,_,g⟩ := ih (by omega) (by unfold prev;omega) old
    rw [show 64-i=64-(i+1)+1 by omega,wordRun,Bool.and_eq_true,e] at g
    exact ⟨_,Nat.le_max_left _ _,by omega,g.2⟩

private theorem followWord (balance : b+d=c+28) (hlo : 64≤H) (test : wordCheck b H W=true)
    (time : j≤64) (low : x≤64 ∨ i=0 ∧ x≤H) (tag : Tagged 2 c d i x)
    (path : Track c d i x j y) :
    ∃ z, y≤z ∧ wordRun b W (64-j) j (phase c d j y) z=true := by
  induction path with
  | start =>
    obtain ⟨z,above,init,g⟩ := suffixWord hlo test time (Nat.mod_lt _ (by decide : 0<7)) tag
    exact ⟨z,by omega,g⟩
  | @step k v w _ le update ih =>
    obtain ⟨z,t,g⟩ := ih (by omega)
    rw [show 64-k=64-(k+1)+1 by omega,wordRun,Bool.and_eq_true,decide_eq_true_eq] at g
    rw [update]
    exact ⟨_,stepBound balance time t g.1 le,g.2⟩

theorem wordSound (balance : b+d=c+28) (hlo : 64≤H) (hhi : H<4096)
    (wlo : 64≤W) (whi : W<4096) (test : wordCheck b H W=true) :
    WordBound c d H W := by
  intro i j x y time low tag path
  by_cases same : j=i
  · rw [path.same same];omega
  obtain ⟨z,t,g⟩ := followWord balance hlo test time low tag path
  by_cases endTime : j=64
  · rw [show 64-j=0 by omega,wordRun,decide_eq_true_eq] at g
    exact ⟨by omega,by omega⟩
  rw [show 64-j=64-(j+1)+1 by omega,wordRun,Bool.and_eq_true,decide_eq_true_eq] at g
  exact ⟨by omega,by omega⟩

end Classification.Octal.Lag
