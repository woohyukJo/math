import Classification.General.BlockEval
import Classification.General.BlockGraph

/-!
The forward free-edge check maintains the largest potential at every
position far enough behind the current one. This turns the quadratic
test over pairs of positions into a linear scan.
-/
namespace Classification.General.Block

def Job.data (J : Job) (t : Eval.Tables) (table : Array Nat) : Data :=
  ⟨J.k,J.W,J.S,J.C,J.cut,Eval.atNode J table,
    fun e => t.pay[(e+J.cut).toNat]?.getD 0⟩

/-- A restricted job is only used when a group is a single phase
and the period divides the radix. Other jobs check every phase. -/
def Fits (J : Job) (r : Obstruction.Row) (g : Nat) :=
  J.b = r.b ∧ J.x = r.x ∧ J.ell = r.ell ∧
    (J.slot = none ∨ J.slot = some g ∧ r.groups = J.ell ∧ J.ell ∣ J.b)

namespace Eval

variable {J : Job} {table : Array Nat} {n i j x y h k : Nat} {p : Nat → Bool}

theorem checked_at (ok : allBelow p n = true) (lt : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow] at ok
    split at ok
    · rename_i top
      by_cases eq : i = n
      · rwa [eq]
      exact ih ok (by omega)
    contradiction

theorem node_bound (J : Job) (table : Array Nat) (x i : Nat) : atNode J table x i ≤ J.C := by
  unfold atNode
  split
  · exact Nat.zero_le _
  exact Nat.min_le_left _ _

theorem row_le (hi : i < n) : atNode J table x i ≤ rowMax J table x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rowMax]
    by_cases eq : i = n
    · rw [eq]; exact Nat.le_max_left _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_right _ _)

theorem earlier_now (past : ∀ y, y+J.jump < k → ∀ j < J.ell, atNode J table y j ≤ h)
    (far : y+J.jump ≤ k) (small : j < J.ell) :
    atNode J table y j ≤ earlierMax J table k h := by
  rw [earlierMax,if_pos (by omega)]
  by_cases exactRow : y+J.jump = k
  · rw [show k-J.jump=y by omega]
    exact Nat.le_trans (row_le small) (Nat.le_max_right _ _)
  exact Nat.le_trans (past y (by omega) j small) (Nat.le_max_left _ _)

theorem ordered_sound (check : ordered J table n k h = true)
    (past : ∀ y, y+J.jump < k → ∀ j < J.ell, atNode J table y j ≤ h)
    (lo : k ≤ x) (hi : x < k+n) (far : y+J.jump ≤ x)
    (live : i < J.ell) (small : j < J.ell) :
    atNode J table y j ≤ atNode J table x i := by
  induction n generalizing k h with
  | zero => omega
  | succ n ih =>
    rw [ordered] at check
    split at check
    · rename_i current
      by_cases start : x = k
      · subst x
        exact Nat.le_trans (earlier_now past far small)
          (of_decide_eq_true (checked_at current live))
      exact ih check (fun _ lt _ hb => earlier_now past (by omega) hb)
        (by omega) (by omega)
    contradiction

theorem free (ok : ordered J table J.P 0 0 = true)
    (hx : x < J.P) (far : y+J.jump ≤ x)
    (hi : i < J.ell) (hj : j < J.ell) :
    atNode J table y j ≤ atNode J table x i :=
  ordered_sound ok (fun _ lt => False.elim (Nat.not_lt_zero _ lt))
    (Nat.zero_le _) (by omega) far hi hj

end Eval
end Classification.General.Block
