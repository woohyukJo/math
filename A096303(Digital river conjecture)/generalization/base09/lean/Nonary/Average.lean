import Nonary.Rev
namespace Nonary

def cost : Nat → Nat
  | 0 => 0
  | i+1 => cost i+s i

theorem costPart (i r : Nat) (h : r ≤ 9) :
    cost (9*i+r)=cost (9*i)+r*s i+cost r := by
  induction r with
  | zero => simp [cost]
  | succ r ih =>
    rw [← Nat.add_assoc,cost,ih (by omega),s_digit i r h,Nat.succ_mul r]
    conv => rhs; arg 2; rw [cost,small r h]
    omega

theorem lowCost (r : Nat) (h : r ≤ 9) : cost r ≤ 4*r ∧ (r=9 → cost r=36) := by
  have haux (n : Nat) (u : n≤9) : cost n = (n*(n-1))/2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [cost,ih (by omega),small n u,Nat.add_sub_cancel,Nat.succ_mul,Nat.mul_sub,Nat.mul_one]

      by_cases b : n=0
      · subst n;decide
      have l := Nat.le_mul_of_pos_left n (by omega : 0<n)
      omega
  rw [haux r h]
  have t := Nat.mul_le_mul_left r (by omega : r-1≤8)
  exact ⟨by omega,fun e => by subst r;decide⟩

theorem costFull (i : Nat) : cost (9*i)=9*cost i+36*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,costPart i 9 (by decide),ih,(lowCost 9 (by decide)).2 rfl,cost,Nat.mul_succ]
    omega

theorem average (u n : Nat) (h : n ≤ 9^u) : cost n ≤ 4*u*n := by
  induction u generalizing n with
  | zero =>
    have := lowCost n (by omega)
    rw [show cost n=0 by
      rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> simp [cost,s_zero]]
    omega
  | succ u ih =>
    rw [Nat.pow_succ] at h
    let i := n/9
    let r := n%9
    have e : n=9*i+r := by unfold i r;omega
    have r9 : r<9 := by unfold r;omega
    have a := ih i (by omega)
    have b : r*cost (i+1) ≤ r*(4*u*(i+1)) := by
      by_cases hz : r=0
      · rw [hz]; simp
      exact Nat.mul_le_mul_left r (ih (i+1) (by omega))
    rw [cost,Nat.mul_add,Nat.mul_succ (4*u),Nat.mul_add] at b
    have d := Nat.mul_le_mul_left (9-r) a
    rw [Nat.sub_mul,Nat.sub_mul] at d
    have d1 := Nat.mul_le_mul_right (cost i) (Nat.le_of_lt r9)
    have d2 := Nat.mul_le_mul_right (4*u*i) (Nat.le_of_lt r9)
    have l := (lowCost r (by omega)).1
    rw [e,costPart i r (by omega),costFull,Nat.mul_add (4*(u+1)),
      Nat.mul_left_comm (4*(u+1)) 9,Nat.mul_succ 4,Nat.add_mul,Nat.add_mul,Nat.mul_comm (4*u) r]
    omega

end Nonary
