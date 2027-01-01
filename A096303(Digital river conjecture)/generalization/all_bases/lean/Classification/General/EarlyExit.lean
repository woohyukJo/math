import Classification.General.WordPrefix
import Classification.General.CenterRequests

/-! Assembly of the two early-exit arguments. The same clock bound
works on both branches. The twenty centered requests are determined
by the full key (radix, representative, group, price). -/
namespace Classification.General.EarlyExit

open ExitEval Physical Physical.Post

variable {r : Obstruction.Row} {D : Requests.Data} {u : Request}

theorem time (hr : r ∈ Obstruction.rows) : Center.V r.b + 1 ≤ LowerWord.clock r.b := by
  have hb := (Obstruction.row_radix hr).1
  have le := Nat.pow_le_pow_right (by omega : 0 < r.b) (by decide : 3 ≤ 5)
  unfold Center.V Center.Q LowerWord.clock
  omega

/-- Fill both fields of the comparison criterion with a common
clock bound. No relation between the entry thresholds on different
groups is required. -/
theorem assemble (mem : (r,D) ∈ rows)
    (supply : ∀ v : Request, v.row ∈ Obstruction.rows → v ∈ commons ++ more →
      v.Input (LowerWord.clock v.row.b)) : ExitEval.Inputs r D := by
  have hr := row mem
  have hb := (Obstruction.row_radix hr).1
  have two : 2 ≤ LowerWord.clock r.b := by unfold LowerWord.clock; omega
  constructor
  · exact ⟨_,two,fun g hg => supply (common r D g) hr
      (List.mem_append_left _ (common_mem mem hg))⟩
  intro i hi need
  have selected : special r D i ∈ more :=
    List.mem_flatMap.mpr ⟨(r,D),mem,List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,need⟩,rfl⟩⟩
  exact ⟨_,two,supply (special r D i) hr (List.mem_append_right _ selected)⟩

/-- Quantifier form for use with any odd part. -/
theorem split_odd {n : Nat} (pos : 0 < n) : ∃ a m : Nat, n=2^a*m ∧ m%2=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases odd : n%2=1
    · exact ⟨0,n,by simp,odd⟩
    obtain ⟨a,m,h,hm⟩ := ih (n/2) (by omega) (by omega)
    exact ⟨a+1,m,by rw [Nat.pow_succ',Nat.mul_assoc,← h]; omega,hm⟩

end Classification.General.EarlyExit
