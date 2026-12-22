import Classification.Seven.Highest

namespace Classification.Seven.Fast

private def rounded (c q i z : Nat) := z+(i+1+5*(z+c+q))%6

private def score (v : Nat) :=
  min (v+dig v) (min (v+6+dig (v+6)) (min (v+12+dig (v+12))
    (min (v+18+dig (v+18)) (v+24+dig (v+24)))))

/-- Five candidates suffice in a single residue class. Even when
    the input crosses 343, its digit sum is bounded by 24. -/
private theorem lower {v x : Nat} (small : x<686) (le : v≤x) (same : v%6=x%6) :
    score v≤x+R.s x := by
  unfold score
  by_cases far : v+24≤x
  · have : R.s v≤24 := R.lowDigits 4 _ (by change v<2401;omega)
    rw [← digEq v (by omega)]
    omega
  rw [digEq x (by omega)]
  rcases (show x=v ∨ x=v+6 ∨ x=v+12 ∨ x=v+18 by omega) with rfl|rfl|rfl|rfl <;> omega

private def test (c H : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,z => decide (H≤z)
  | n+1,i,q,z =>
    let next := score (rounded c q i z)+c
    decide (H≤z) || (decide (dig i≤next) && test c H n (i+1) (2*q%6) (next-dig i))

set_option maxHeartbeats 3000000 in
private theorem localChecks :
    ([4,7,8].all fun c => (List.range 3).all fun i =>
      [2,4].all fun q => test c 343 (49+(if c=4 then 2 else 0)-i) i q 0)=true ∧
    ([7,8].all fun c => (List.range 11).all fun i =>
      [2,4].all fun q => test c 686 (98-i) i q 0)=true := by decide +kernel

/-- The position prefix is constant through the last input. Clock
    carries can only decrease the cost, by subadditivity. -/
private theorem sound {c C n i x z H T : Nat} (cap : H≤686) (limit : T≤98)
    (space : ∀ v<H, R.s (7*C+v)=R.s C+R.s v)
    (time : i+n≤T) (low : z≤x)
    (g : test c H n i (phase c 0 (C+i) (7*C+x)) z=true) :
    ∃ j y, j≤C+T ∧ 7*C+H≤y ∧ Path c (C+i) (7*C+x) j y := by
  induction n generalizing i x z with
  | zero =>
    rw [test,decide_eq_true_eq] at g
    exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases top : H≤x
    · exact ⟨_,_,by omega,by omega,.refl _ _⟩
    simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := rounded c (phase c 0 (C+i) (7*C+x)) i z
    have cand : v≤x ∧ v%6=x%6 := by unfold v rounded phase;omega
    have bound := lower (by omega : x<686) cand.1 cand.2
    have position := space x (by omega)
    have clock := R.subadd C i
    rw [digEq i (by omega)] at clock
    let y := x+R.s (7*C+x)+c-R.s (C+i)
    change dig i≤score v+c at safe
    have eq : 7*C+y+R.s (C+i)=7*C+x+R.s (7*C+x)+c := by unfold y;omega
    have start : score v+c-dig i≤y := by unfold y;omega
    have next : phase c 0 (C+(i+1)) (7*C+y)=
        2*phase c 0 (C+i) (7*C+x)%6 := by
      have := residue (7*C+x)
      have := residue (C+i)
      unfold phase;omega
    rw [← next] at more
    obtain ⟨j,w,lim,high,p⟩ := ih (by omega) start more
    exact ⟨j,w,lim,high,.step eq p⟩

theorem localBlock {c C i x : Nat} (co : c=4 ∨ c=7 ∨ c=8)
    (align : 49 ∣ C) (time : i≤2) (tag : Tagged c 0 (C+i) (7*C+x)) :
    ∃ j y, j≤C+49+(if c=4 then 2 else 0) ∧ 7*C+343≤y ∧ Path c (C+i) (7*C+x) j y := by
  have g := localChecks.1
  simp only [List.all_eq_true,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at g
  have space (v : Nat) (lt : v<343) : R.s (7*C+v)=R.s C+R.s v := by
    have div : 7^3 ∣ 7*C := Nat.mul_dvd_mul_left 7 align
    have shift : R.s (7*C+0)=R.s C+0 := R.digit _ _ R.pos
    rw [Nat.add_zero,Nat.add_zero] at shift
    rw [rightDigits div lt,shift]
  rw [Nat.add_assoc]
  exact sound (by decide) (by split <;> decide) space (by omega) (Nat.zero_le x)
    (g c co i (by omega) _ tag)

theorem initial {c i x : Nat} (co : c=7 ∨ c=8) (time : i≤10) (tag : Tagged c 0 i x) :
    ∃ j y, j≤98 ∧ 686≤y ∧ Path c i x j y := by
  have g := localChecks.2
  simp only [List.all_eq_true,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at g
  have space (v : Nat) (_ : v<686) : R.s (7*0+v)=R.s 0+R.s v := by
    rw [Nat.mul_zero,Nat.zero_add,R.s_zero,Nat.zero_add]
  have test := g c co i (by omega) _ tag
  have h := sound (by decide) (by decide : 98≤98) space (by omega : i+(98-i)≤98)
    (Nat.zero_le x) (by rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add];exact test)
  simpa only [Nat.zero_add,Nat.mul_zero] using h

end Classification.Seven.Fast
