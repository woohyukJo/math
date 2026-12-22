import Classification.OctalFastCheck
import Classification.OctalRestartBase

namespace Classification.Octal.Fast
open Ascend Envelope

variable {a C i x z n : Nat}

theorem alignPhase (C i x : Nat) :
    phase 4 0 (C+i) (8*C+x)=phase 4 0 i x := by
  unfold phase;omega

/-- The position prefix separates while x is below 512. The clock
    can carry at local time 64, so only use subadditivity for its cost. -/
theorem sound (aligned : 64 ∣ C) (hi : i+n≤68) (le : z≤x)
    (g : test n i (phase 4 0 i x) z=true) :
    ∃ j y, j≤C+(i+n) ∧ 8*(C+64)≤y ∧ Path 4 (C+i) (8*C+x) j y := by
  induction n generalizing i x z with
  | zero =>
    rw [test,decide_eq_true_eq] at g
    exact ⟨C+i,8*C+x,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases top : 512≤x
    · exact ⟨C+i,8*C+x,by omega,by omega,.refl _ _⟩
    simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := Restart.round 3 (phase 4 0 i x) i z
    have rounded : v≤x ∧ v%7=x%7 := by unfold v Restart.round phase;omega
    have bound := Restart.leastBound (by omega : v≤582) rounded.1 rounded.2
    have d := digEq i (by omega)
    have pos : O.s (8*C+x)=O.s C+O.s x := by
      have h : 512 ∣ 8*C := Nat.mul_dvd_mul_left 8 aligned
      rw [Speed.prefixDigits (n:=3) h (by change x<512;omega),Speed.octShift]
    have cost := O.subadd C i
    let y := x+O.s (8*C+x)+4-O.s (C+i)
    have step : y+O.s (C+i)=x+O.s (8*C+x)+4 := by unfold v at bound;unfold y;omega
    have eq : phase 4 0 (i+1) y=2*phase 4 0 i x%7 := by
      have := residue (8*C+x)
      have := residue (C+i)
      unfold phase;omega
    rw [← eq] at more
    obtain ⟨j,w,lim,high,p⟩ := ih (by omega) (by unfold v at bound;omega) more
    exact ⟨j,w,by omega,high,.step (y:=8*C+y) (by omega) p⟩

/-- A coefficient-four word advances the target by 512 at every
    aligned start, including starts already delayed by the full allowance. -/
theorem localExit (ha : a=1 ∨ a=2) (aligned : 64 ∣ C) (time : i≤delay a)
    (high : 8*C≤x) (tag : Tagged a 4 0 (C+i) x) :
    ∃ j y, j≤C+64+delay a ∧ 8*(C+64)≤y ∧ Path 4 (C+i) x j y := by
  have g : table a=true := by
    rcases ha with rfl|rfl
    · exact checked.1
    exact checked.2
  simp only [table,List.all_eq_true,List.mem_range] at g
  let u := x-8*C
  have id : 8*C+u=x := Nat.add_sub_of_le high
  have entry : phase 4 0 i u ∈ (if a=1 then [3,5,6] else [1,2,4]) := by
    have lo : phase 4 0 i u<7 := Nat.mod_lt _ (by decide)
    unfold Tagged at tag
    rw [← id,alignPhase] at tag
    unfold octLabel at tag
    by_cases e : a=1
    · rw [if_pos e] at tag ⊢
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      split at tag <;> first | omega | (split at tag <;> omega)
    rw [if_neg e] at tag ⊢
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    split at tag <;> first | omega | (split at tag <;> omega)
  have limit : delay a≤4 := by unfold delay;split <;> omega
  have result := sound aligned (by omega) (Nat.zero_le u) (g i (by omega) _ entry)
  rw [id,show i+(64+delay a-i)=64+delay a by omega,← Nat.add_assoc] at result
  exact result

end Classification.Octal.Fast
