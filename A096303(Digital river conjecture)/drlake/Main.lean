/-
  The proof of `A096303.Statement` (`Statement.lean`) from the candidate proof
  `DR.Cand.conjecture` (`DRCand.lean`): the two formulations agree definitionally up to
  the shape of the digit sum and of iteration.
-/
import Statement
import DRCand

namespace A096303

theorem s2_eq (n : Nat) : s2 n = DR.s2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [s2, DR.s2]
    by_cases h : n = 0
    · simp [h]
    · rw [if_neg h, dif_neg h, ih (n / 2) (by omega)]

theorem F_eq : F = DR.step := by
  funext n; unfold F DR.step; rw [s2_eq]

theorem iterate_eq (k x : Nat) : Fpow k x = DR.iter DR.step k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => show Fpow k (F x) = DR.iter DR.step k (DR.step x); rw [ih, F_eq]

/-- **Main theorem.** -/
theorem statement : Statement := by
  intro n hn
  obtain ⟨x, ⟨i, hi⟩, ⟨j, hj⟩⟩ := DR.Cand.conjecture n hn
  exact ⟨i, j, by rw [iterate_eq, iterate_eq, hi, hj]⟩

end A096303
