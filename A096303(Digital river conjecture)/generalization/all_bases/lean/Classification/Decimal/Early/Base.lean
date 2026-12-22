import Classification.Decimal.Front.Dip

namespace Classification.Decimal.Early
open Ascend
open Restart (least)

/-- The four smallest inputs in the residue class suffice, since
    the sum of four decimal digits is at most 36. -/
private theorem leastBound {z y : Nat} (small : z<10000) (le : z≤y) (same : z%9=y%9) :
    least z 3≤y+D.s y := by
  have f (n : Nat) (u : Nat) (h : u≤n) : least z n≤z+9*u+dig (z+9*u) := by
    induction n with
    | zero => rw [show u=0 by omega,least,Nat.mul_zero,Nat.add_zero];omega
    | succ n ih =>
      rw [least]
      by_cases e : u=n+1
      · subst u;exact Nat.min_le_right _ _
      exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))
  by_cases near : y≤z+27
  · have g := f 3 ((y-z)/9) (by omega)
    rw [show z+9*((y-z)/9)=y by omega,← digEq y (by omega)] at g
    exact g
  have g := f 3 0 (by decide)
  rw [Nat.mul_zero,Nat.add_zero,← digEq z (by omega)] at g
  have : D.s z≤36 := D.lowDigits 4 z small
  omega

private def check : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,x => decide (10000≤x)
  | n+1,i,q,x =>
    let z := x+(i+8*(x+4+q))%9
    let gain := least z 3+5
    decide (10000≤x) ||
      (decide (dig i≤gain) && check n (i+1) (2*q%9) (gain-dig i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem baseChecked : [1,2,4,5,7,8].all (fun q => check 1350 2 q 0)=true := by
  decide +kernel

private theorem baseSound {n i x z : Nat} (time : i+n≤3000) (le : z≤x)
    (g : check n i (Envelope.phase 5 0 i x) z=true) :
    ∃ j y, j≤3000 ∧ 10000≤y ∧ Path 5 i x j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    exact ⟨i,x,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases hit : 10000≤x
    · exact ⟨i,x,by omega,hit,.refl _ _⟩
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := z+(i+8*(z+4+Envelope.phase 5 0 i x))%9
    have rounded : v≤x ∧ v%9=x%9 := by unfold v Envelope.phase;omega
    have bound := leastBound (by omega : v<10000) rounded.1 rounded.2
    have digitValue := digEq i (by omega)
    let y := x+D.s x+5-D.s i
    have step : y+D.s i=x+D.s x+5 := by unfold y;unfold v at bound;omega
    have eq : Envelope.phase 5 0 (i+1) y=2*Envelope.phase 5 0 i x%9 := by
      have := residue x
      have := residue i
      unfold Envelope.phase;omega
    rw [← eq] at more
    obtain ⟨j,w,lim,top,p⟩ := ih (by omega) (by unfold v at bound;omega) more
    exact ⟨j,w,lim,top,.step step p⟩

theorem base {i x : Nat} (time : i≤2) (ph : allowed 5 i x=true) :
    ∃ j y, j≤3000 ∧ 10000≤y ∧ Path 5 i x j y := by
  have advance : ∃ z, Path 5 i x 2 z := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · let y := x+D.s x+5
      exact ⟨y+D.s y+4,.step (y:=y) (by rw [D.s_zero,Nat.add_zero])
        (.step (by rw [show D.s (0+1)=1 from D.small 1 (by decide)]) (.refl _ _))⟩
    · exact ⟨x+D.s x+4,.step (by rw [show D.s 1=1 from D.small 1 (by decide)]) (.refl _ _)⟩
    exact ⟨x,.refl _ _⟩
  obtain ⟨z,p⟩ := advance
  have tag : Envelope.Tagged 5 0 2 z := by
    have h := p.phase ph
    unfold allowed at h
    rw [decide_eq_true_eq] at h
    unfold Envelope.Tagged Envelope.phase
    omega
  have pass := List.all_eq_true.mp baseChecked _ (Envelope.phases tag)
  obtain ⟨j,y,t,top,q⟩ := baseSound (by decide) (Nat.zero_le z) pass
  exact ⟨j,y,t,top,p.trans q⟩

end Classification.Decimal.Early
