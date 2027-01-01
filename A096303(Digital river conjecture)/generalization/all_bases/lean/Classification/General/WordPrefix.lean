import Classification.General.WordEarly
import Classification.General.ExitCriterion

/-! The signed requests up to the terminal cell, with a common
initial clock cutoff at all prices in each radix. -/
namespace Classification.General.LowerWord
open ExitEval

def clock (b : Nat) := b^5+b+1

variable {J : Job} {r : Obstruction.Row} {A : Int} {g I : Nat}

theorem prefix_ok (hr : r ∈ Obstruction.rows) (mem : J ∈ roster)
    (use : usable r g A J = true) (terminal : test J = true)
    (word : check J = true)
    (law : Recover.Law r J.a J.allowance J.delay (J.h+2))
    (size : r.b^5+r.b ≤ I) :
    Prefix r g A J I (buffer J I) (I+r.b^3+8) := by
  intro h deep s t i x cut _ time pos start idx norm below steps
  obtain ⟨eq,_,period,groups,gEq,low,high⟩ := of_decide_eq_true use
  have hb := base mem
  have charge : A = J.a + ↑(liftBy J A) := by unfold liftBy; omega
  have cap := of_decide_eq_true (Bool.and_eq_true_iff.mp terminal).1
  have shift : liftBy J A < J.b := by unfold liftBy; omega
  have enough := pow_grows (by omega : 2 ≤ r.b) h
  have atEnd : I < s := by omega
  have large : 4 ≤ h := by omega
  have own : i%J.groups=J.g := by rw [groups,gEq,idx]
  have labels := initial_phase mem hr use idx
  have law' : Repair J (liftBy J A) ↑(2^i*r.x : Nat) := of_law eq shift law i
  rw [← eq] at cut norm below steps size
  rw [charge] at norm steps
  have conclusion := follow mem word own large cut shift law' size time atEnd
    pos start norm labels below steps
  unfold atIndex at conclusion
  rwa [period] at conclusion

theorem signed_input {u : Request} (hr : u.row ∈ Obstruction.rows)
    (other : u.center ≠ true) (terminal : roster.all test = true)
    (words : roster.all check = true)
    (recovery : ∀ J ∈ roster, usable u.row u.g u.price J = true →
      Recover.Law u.row J.a J.allowance J.delay (J.h+2)) :
    u.Input (clock u.row.b) := by
  rw [Request.Input,if_neg other]
  intro J picked
  have key : J ∈ roster := List.mem_of_find?_eq_some picked
  have use : usable u.row u.g u.price J = true := List.find?_some picked
  exact ⟨_,_,prefix_ok hr key use (List.all_eq_true.mp terminal J key)
    (List.all_eq_true.mp words J key) (recovery J key use) (Nat.le_succ _)⟩

end Classification.General.LowerWord
