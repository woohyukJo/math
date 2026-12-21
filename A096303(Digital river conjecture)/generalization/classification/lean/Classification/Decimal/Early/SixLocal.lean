import Classification.Decimal.Front.Dip

namespace Classification.Decimal.Early
open Ascend

/-- Round a lower bound up to the given comparison phase. The prefixes
    C and 10C cancel modulo nine. -/
private def rounded (q i z : Nat) := z+(i+8*(z+5+q))%9

private def test : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,z => decide (1000≤z)
  | n+1,i,q,z =>
    let v := rounded q i z
    decide (1000≤z) || (decide (dig i≤v+dig v+6) &&
      test n (i+1) (2*q%9) (v+dig v+6-dig i))

set_option maxHeartbeats 1500000 in
private theorem checked : ((List.range 3).all fun i =>
    [1,2,4,5,7,8].all fun q => test (102-i) i q 0)=true := by
  decide +kernel

/-- Below 1000 the map is monotone within each residue modulo nine,
    so the first candidate realizes the required lower bound. -/
private theorem sound {C n i x z : Nat} (align : 100 ∣ C) (time : i+n≤102) (low : z≤x)
    (g : test n i (Envelope.phase 6 0 (C+i) (10*C+x)) z=true) :
    ∃ j y, j≤C+102 ∧ 10*C+1000≤y ∧ Path 6 (C+i) (10*C+x) j y := by
  induction n generalizing i x z with
  | zero =>
    rw [test,decide_eq_true_eq] at g
    exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases top : 1000≤x
    · exact ⟨_,_,by omega,by omega,.refl _ _⟩
    simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := rounded (Envelope.phase 6 0 (C+i) (10*C+x)) i z
    have candidate : v≤x ∧ v%9=x%9 := by unfold v rounded Envelope.phase;omega
    have same : D.EqD v x := by
      refine ⟨((v/9:Nat):Int)-((x/9:Nat):Int),?_⟩
      change (v:Int)=x+9*_
      omega
    have lower : v+D.s v≤x+D.s x := D.monotone same candidate.1 (by change x<1000;omega)
    rw [digEq v (by omega)] at lower
    have div : 10^3 ∣ 10*C := Nat.mul_dvd_mul_left 10 align
    have position := Speed.prefixDigits div (show x<10^3 by omega)
    rw [Speed.tenShift] at position
    -- Subadditivity also covers a carry into the prefix at 100 or 101.
    have clock := D.subadd C i
    rw [digEq i (by omega)] at clock
    let y := x+D.s (10*C+x)+6-D.s (C+i)
    change dig i≤v+dig v+6 at safe
    have eq : 10*C+y+D.s (C+i)=10*C+x+D.s (10*C+x)+6 := by unfold y;omega
    have bound : v+dig v+6-dig i≤y := by unfold y;omega
    have next : Envelope.phase 6 0 (C+(i+1)) (10*C+y)=
        2*Envelope.phase 6 0 (C+i) (10*C+x)%9 := by
      have := residue (10*C+x)
      have := residue (C+i)
      unfold Envelope.phase;omega
    rw [← next] at more
    obtain ⟨j,w,lim,high,p⟩ := ih (by omega) bound more
    exact ⟨j,w,lim,high,.step eq p⟩

theorem localSix {C i x : Nat} (align : 100 ∣ C) (time : i≤2)
    (ph : allowed 6 (C+i) (10*C+x)=true) :
    ∃ j y, j≤C+102 ∧ 10*C+1000≤y ∧ Path 6 (C+i) (10*C+x) j y := by
  have g := checked
  simp only [List.all_eq_true,List.mem_range] at g
  have tag : Envelope.Tagged 6 0 (C+i) (10*C+x) := by
    unfold Envelope.Tagged Envelope.phase
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
    exact of_decide_eq_true ph
  exact sound align (by omega : i+(102-i)≤102) (Nat.zero_le x)
    (g i (by omega) _ (Envelope.phases tag))

end Classification.Decimal.Early
