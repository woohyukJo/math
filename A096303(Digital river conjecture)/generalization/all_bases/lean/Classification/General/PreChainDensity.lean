import Classification.General.PreChainBudget
import Classification.General.Layout

/-! Integer overlap of two sets of orders. The potential bounds replace the asymptotic upper mean, including all rounding errors at finite orders. -/
namespace Classification.General.PreFast.Chain

variable {α β : Type} {P Q : α → Prop} {S : β → Prop} {R : α → β → Prop}
  {k m n t K H B N i j l u : Nat}

open PreNearby.Spread
variable {b A D E g M C J : Nat} {V z : Nat → Nat}

namespace Budget
variable (bill : Budget V z u H)
include bill

theorem order (hb : 2≤b) (J : Nat) :
    ∃ N, ∀ n≥N, ∃ l≥J, 2*(n+3)≤b^(l+1) ∧ 2*(l+1)≤n ∧ z l≤u := by
  let R := 2*(u+2)
  have pos : 0<R := by unfold R;omega
  obtain ⟨L,large⟩ := affine_pow hb (2*R) (2*R+6)
  refine ⟨(H+V H+J+L+1)*R,?_⟩
  intro n hn
  let j := n/R
  have high : H+V H+J+L+1≤j := (Nat.le_div_iff_mul_le pos).mpr hn
  have small : j*R≤n := Nat.div_mul_le_self _ _
  have top : n<(j+1)*R := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  obtain ⟨l,left,right,loss⟩ := bill.small (by omega : H≤j)
  have bound := bill.potential (by omega : H≤j)
  have big := large j (by omega)
  rw [Nat.mul_assoc 2 R j,Nat.mul_comm R j] at big
  rw [Nat.succ_mul] at top
  refine ⟨l,by omega,?_,?_,loss⟩
  · exact Nat.le_trans (by omega : 2*(n+3)≤b^j)
      (Nat.pow_le_pow_right (by omega) (by omega))
  change j*(2*(u+2))≤n at small
  rw [Nat.mul_left_comm j 2,Nat.mul_add,Nat.mul_two] at small
  omega

theorem overlap {P : Nat → Prop} (gap : D*u<A*E)
    (tall : A*C+D*(A*H+V H)<M)
    (many : E*M≤D*count P M+C) :
    ∃ h<M, P h ∧ (h<H ∨ z h<A) := by
  apply Classical.byContradiction
  intro none
  let bad := fun h => h<M ∧ P h
  have bound := bill.rare (P:=bad) (B:=A)
    (fun i hi both => Nat.le_of_not_gt fun l => none ⟨i,both.1,both.2,.inr l⟩) M
  have within := mono (P:=P) (Q:=bad) (n:=M) (fun _ l p => ⟨l,p⟩)
  have up := Nat.le_trans (Nat.mul_le_mul_left A within) bound
  have price := Nat.mul_le_mul_left D up
  have cost := Nat.mul_le_mul_left A many
  have less := Nat.mul_le_mul_right M (by omega : D*u+1≤A*E)
  rw [Nat.succ_mul] at less
  rw [Nat.mul_add D (A*H+V H),Nat.mul_comm M u,← Nat.mul_assoc D u M] at price
  rw [Nat.mul_add,← Nat.mul_assoc A E,Nat.mul_left_comm A D] at cost
  omega
end Budget

end Classification.General.PreFast.Chain
