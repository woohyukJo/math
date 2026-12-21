import Classification.Six.Highest

namespace Classification.Six.Fast

/-- Round a lower bound up to the given comparison phase. The prefixes
    C and 6C cancel modulo five. -/
private def rounded (c q i z : Nat) := z+(i+1+4*(z+c+q))%5

private def test (c : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,z => decide (216≤z)
  | n+1,i,q,z =>
    let v := rounded c q i z
    decide (216≤z) || (decide (dig i≤v+dig v+c) &&
      test c n (i+1) (2*q%5) (v+dig v+c-dig i))

set_option maxHeartbeats 1500000 in
private theorem checked : ((List.range' 4 4).all fun c =>
    (List.range 3).all fun i =>
      (List.range' 1 4).all fun q => test c (38-i) i q 0)=true := by
  decide +kernel

/-- Below 216 the map is monotone within each residue modulo five,
    so the first candidate realizes the required lower bound. -/
private theorem sound {c C n i x z : Nat} (align : 36 ∣ C) (time : i+n≤38) (low : z≤x)
    (g : test c n i (phase c 0 (C+i) (6*C+x)) z=true) :
    ∃ j y, j≤C+38 ∧ 6*C+216≤y ∧ Path c (C+i) (6*C+x) j y := by
  induction n generalizing i x z with
  | zero =>
    rw [test,decide_eq_true_eq] at g
    exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases top : 216≤x
    · exact ⟨_,_,by omega,by omega,.refl _ _⟩
    simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := rounded c (phase c 0 (C+i) (6*C+x)) i z
    have candidate : v≤x ∧ v%5=x%5 := by unfold v rounded phase;omega
    have same : R.EqD v x := by
      refine ⟨((v/5:Nat):Int)-((x/5:Nat):Int),?_⟩
      change (v:Int)=x+5*_
      omega
    have lower : v+R.s v≤x+R.s x := R.monotone same candidate.1 (by change x<216;omega)
    rw [digEq v (by omega)] at lower
    have div : 6^3 ∣ 6*C := Nat.mul_dvd_mul_left 6 align
    have position := rightDigits div (show x<6^3 by omega)
    have shift : R.s (6*C+0)=R.s C+0 := R.digit _ _ R.pos
    rw [Nat.add_zero,Nat.add_zero] at shift
    rw [shift] at position
    -- Subadditivity also covers a carry into the prefix at 36 or 37.
    have clock := R.subadd C i
    rw [digEq i (by omega)] at clock
    let y := x+R.s (6*C+x)+c-R.s (C+i)
    change dig i≤v+dig v+c at safe
    have eq : 6*C+y+R.s (C+i)=6*C+x+R.s (6*C+x)+c := by unfold y;omega
    have bound : v+dig v+c-dig i≤y := by unfold y;omega
    have next : phase c 0 (C+(i+1)) (6*C+y)=
        2*phase c 0 (C+i) (6*C+x)%5 := by
      have := residue (6*C+x)
      have := residue (C+i)
      unfold phase;omega
    rw [← next] at more
    obtain ⟨j,w,lim,high,p⟩ := ih (by omega) bound more
    exact ⟨j,w,lim,high,.step eq p⟩

theorem localBlock {a c C i x : Nat} (co : 4≤c ∧ c≤7)
    (div : 36 ∣ C) (time : i≤2) (tag : Tagged a c 0 (C+i) (6*C+x)) :
    ∃ j y, j≤C+38 ∧ 6*C+216≤y ∧ Path c (C+i) (6*C+x) j y := by
  have g := checked
  simp only [List.all_eq_true,List.mem_range,List.mem_range'_1] at g
  apply sound div (by omega : i+(38-i)≤38) (Nat.zero_le x)
  apply g c (by omega) i (by omega)
  unfold Tagged side at tag
  split at tag <;> omega

end Classification.Six.Fast
