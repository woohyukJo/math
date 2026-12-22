import Classification.OctalOne

namespace Classification.Octal.Third
open Ascend Envelope

private def tailTest : Bool :=
  [3,5,6].all fun q => run 0 140 1200 140 3584 0 q 140

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem tailChecked : tailTest=true := by decide +kernel

attribute [local irreducible] run

/-- The initial clock can be anywhere in the remaining seven words.
    Each possible phase at that clock is covered by a checked suffix. -/
private theorem suffix {i q : Nat} (tag : octLabel q=3) (low : q<7) (time : i≤3584) :
    ∃ b, run 0 140 1200 140 (3584-i) i q b=true := by
  induction i generalizing q with
  | zero =>
    have g := tailChecked
    rw [tailTest,List.all_eq_true] at g
    refine ⟨140,g q ?_⟩
    unfold octLabel at tag
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    split at tag <;> first | omega | (split at tag <;> omega)
  | succ i ih =>
    let prev := 4*q%7
    have e : 2*prev%7=q := by unfold prev;omega
    have old : octLabel prev=octLabel q := by
      have t := table8.stable ⟨prev,by unfold prev;omega⟩
      change octLabel (2*prev%7)=octLabel prev at t
      rw [e] at t;exact t.symm
    obtain ⟨b,g⟩ := ih (old.trans tag) (by unfold prev;omega) (by omega)
    rw [show 3584-i=3584-(i+1)+1 by omega,run,Bool.and_eq_true,e] at g
    exact ⟨_,g.2⟩

private theorem follow {i x j y : Nat} (small : x≤140)
    (tag : Tagged 1 0 0 i x) (path : Track 0 0 i x j y) (time : j≤3584) :
    ∃ b, run 0 140 1200 140 (3584-j) j (phase 0 0 j y) b=true ∧ y≤max 140 b := by
  induction path with
  | start =>
    obtain ⟨b,g⟩ := suffix tag (Nat.mod_lt _ (by decide)) time
    exact ⟨b,g,by omega⟩
  | @step k v w _ le upd ih =>
    obtain ⟨b,g,t⟩ := ih (by omega)
    rw [show 3584-k=3584-(k+1)+1 by omega,run,Bool.and_eq_true,decide_eq_true_eq] at g
    have top := boundStepSpec (H:=140) (v:=b) (c:=0) (by omega) t
      (by omega : k<4096) (q:=phase 0 0 k v) rfl (y:=w) le
    rw [upd]
    exact ⟨_,g.2,Nat.le_trans top (Nat.le_max_right _ _)⟩

theorem tail {i x y : Nat} (lo : 512≤i) (small : x≤140)
    (tag : Tagged 1 1 0 i x) (p : Path 1 i x 4096 y) : y≤140 := by
  obtain ⟨ph,t⟩ := GateBound.shiftOne (c:=0) (m:=3) lo (by decide) tag (fromPath p)
  change Track 0 0 (i-512) x 3584 y at t
  obtain ⟨b,g,top⟩ := follow small ph t (Nat.le_refl _)
  rw [Nat.sub_self,run,decide_eq_true_eq] at g
  omega

end Classification.Octal.Third
