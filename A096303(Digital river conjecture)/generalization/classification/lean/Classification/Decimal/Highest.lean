import Classification.Decimal.Path

namespace Classification.Decimal.Ascend

variable {C i x : Nat}

private theorem divMono {u v : Nat} (g : u≤v) (m : Nat) : u/10^m≤v/10^m := by
  apply (Nat.le_div_iff_mul_le (by exact D.pow_pos m : 0<10^m)).mpr
  exact Nat.le_trans (Nat.div_mul_le_self _ _) g

/-- A separation at order k implies a highest differing digit. -/
theorem highest {i x k : Nat} (gap : i/10^k < x/10^k) :
    ∃ m≥k, i/10^m < x/10^m ∧ i/10^(m+1)=x/10^(m+1) := by
  have pos : 0<10^k := D.pow_pos _
  have small : 10^k≤x := by
    have := (Nat.le_div_iff_mul_le pos).mp (Nat.lt_of_le_of_lt (Nat.zero_le _) gap)
    rwa [Nat.one_mul] at this
  have less : i<x := by
    by_cases h : x≤i
    · have := divMono h k;omega
    omega
  by_cases e : i/10^(k+1)=x/10^(k+1)
  · exact ⟨k,Nat.le_refl _,gap,e⟩
  have g := divMono (Nat.le_of_lt less) (k+1)
  obtain ⟨m,h,l,r⟩ := highest (k:=k+1) (i:=i) (x:=x) (by omega)
  exact ⟨m,by omega,l,r⟩
termination_by x-k
decreasing_by
  have : k<10^k := D.grows k
  omega

theorem digitBetween {p q : Nat} (lt : p<q) (same : p/10=q/10) :
    D.s (p+1)=D.s p+1 ∧ D.s (p+1)≤D.s q := by
  have step : p%10+1<10 := by omega
  have f : D.s (p+1)=D.s (p/10)+(p%10+1) := by
    rw [show p+1=10*(p/10)+(p%10+1) by omega]
    exact D.digit _ _ step
  have g : D.s p=D.s (p/10)+p%10 := D.s_div _
  have l : D.s q=D.s (q/10)+q%10 := D.s_div _
  rw [same] at f g
  omega

theorem chooseBoundary (align : 100 ∣ C) (early : i<C) (top : C≤x) :
    ∃ m≥2, ∃ B j, 10^m ∣ B ∧ D.s (B-1)+1=D.s B+9*m ∧
      i+1+j=B ∧ j<10^m ∧ B≤x ∧ D.s B≤D.s x := by
  have gap : i/10^2<x/10^2 := by
    obtain ⟨q,eq⟩ := align
    change i/100<x/100
    omega
  obtain ⟨m,hm,lt,same⟩ := highest gap
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at same
  let Q := 10^m
  let p := i/Q
  have pos : 0<Q := D.pow_pos m
  obtain ⟨add,upper⟩ := digitBetween lt same
  have d : i=p*Q+i%Q := by unfold p;rw [Nat.mul_comm,Nat.div_add_mod]
  have lo := Nat.mod_lt i pos
  have e : (p+1)*Q≤x := (Nat.le_div_iff_mul_le pos).mp lt
  have f : D.s ((p+1)*Q)=D.s (p+1) := by
    have g : D.s ((p+1)*Q+0)=D.s (p+1)+D.s 0 := D.prefixSum _ m _ pos
    simpa only [Nat.add_zero,D.s_zero] using g
  refine ⟨m,hm,(p+1)*Q,Q-1-i%Q,⟨p+1,Nat.mul_comm _ _⟩,?_,?_,?_,e,?_⟩
  · have g : D.s (p*Q+(Q-1))=D.s p+D.s (Q-1) :=
      D.prefixSum _ m _ (by change Q-1<Q;omega)
    have h : D.s (Q-1-0)+D.s 0=9*m := D.complement m 0 pos
    rw [Nat.sub_zero,D.s_zero] at h
    rw [f,Nat.succ_mul,show p*Q+Q-1=p*Q+(Q-1) by omega,g]
    change D.s (p+1)=D.s p+1 at add
    omega
  · rw [Nat.succ_mul];omega
  · change Q-1-i%Q<Q;omega
  rw [f]
  have h : D.s x=D.s (x/Q)+D.s (x%Q) := D.splitDigit x m
  change D.s (p+1)≤D.s (x/Q) at upper
  omega

end Classification.Decimal.Ascend
