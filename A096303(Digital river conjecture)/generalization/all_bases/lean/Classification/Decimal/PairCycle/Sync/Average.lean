import Classification.Decimal.PairCycle.Sort.Result

namespace Classification.Decimal.PairCycle.Sync

/-- Sum of the digit sums at 0 through t−1. -/
def digitTotal : Nat → Nat
  | 0 => 0
  | i+1 => digitTotal i + D.s i

/-- Twice the contribution of the last r digits has quadratic term r²−r. -/
theorem digitTail (q r : Nat) (hr : r≤10) :
    2*digitTotal (10*q+r)+r=2*digitTotal (10*q)+r*(2*D.s q)+r*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : D.s (10*q+r)=D.s q+r := D.digit q r hr
    have := ih (by omega)
    rw [← Nat.add_assoc (10*q) r 1,digitTotal,e,Nat.succ_mul r,Nat.succ_mul r,
      Nat.mul_succ r]
    omega

theorem digitDecade (q : Nat) :
    2*digitTotal (10*q)=10*(2*digitTotal q)+90*q := by
  induction q with
  | zero => simp [digitTotal]
  | succ q ih =>
    have := digitTail q 10 (Nat.le_refl _)
    rw [Nat.mul_succ 10 q,Nat.mul_succ 90 q,show digitTotal (q+1)=digitTotal q+D.s q from rfl]
    omega

/-- The two induction bounds for q and q+1 contribute with
    multiplicities 10−r and r. -/
private theorem interpolate {u q r : Nat} (hr : r≤10)
    (left : 2*digitTotal q≤9*u*q)
    (right : 0<r → 2*digitTotal (q+1)≤9*u*(q+1)) :
    10*(2*digitTotal q)+r*(2*D.s q)≤10*(9*u*q)+r*(9*u) := by
  by_cases zero : r=0
  · rw [zero,Nat.zero_mul,Nat.zero_mul];omega
  have a := Nat.mul_le_mul_left (10-r) left
  have b := Nat.mul_le_mul_left r (right (by omega))
  have := Nat.mul_le_mul_right (9*u*q) hr
  rw [Nat.sub_mul,Nat.sub_mul] at a
  rw [digitTotal,Nat.mul_add 2,Nat.mul_succ (9*u),Nat.mul_add r,Nat.mul_add r] at b
  omega

theorem average {u t : Nat} (lt : t≤10^u) : 2*digitTotal t≤9*u*t := by
  induction u generalizing t with
  | zero =>
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
    · exact Nat.le_refl _
    rw [digitTotal,digitTotal,D.s_zero];omega
  | succ u ih =>
    rw [Nat.pow_succ] at lt
    let q := t/10
    let r := t%10
    have eq : 10*q+r=t := Nat.div_add_mod t 10
    have rem : r≤10 := by unfold r;omega
    have line := interpolate (q:=q) rem (ih (by omega)) (fun h => ih (by omega))
    have tail := digitTail q r rem
    rw [digitDecade] at tail
    have := Nat.mul_le_mul_right r rem
    rw [← eq,Nat.mul_succ 9,Nat.add_mul,Nat.mul_add (9*u),Nat.mul_left_comm (9*u) 10 q,
      Nat.mul_comm (9*u) r]
    omega

end Classification.Decimal.PairCycle.Sync
