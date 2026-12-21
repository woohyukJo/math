import Classification.OctalFall

namespace Classification.Octal.Ascend

variable {C i x : Nat}

private theorem divMono {u v : Nat} (g : u≤v) (m : Nat) : u/8^m≤v/8^m := by
  apply (Nat.le_div_iff_mul_le (by exact O.pow_pos m : 0<8^m)).mpr
  exact Nat.le_trans (Nat.div_mul_le_self _ _) g

/-- A separation at order k implies a highest differing digit. -/
theorem highest {i x k : Nat} (gap : i/8^k < x/8^k) :
    ∃ m≥k, i/8^m < x/8^m ∧ i/8^(m+1)=x/8^(m+1) := by
  have pos : 0<8^k := O.pow_pos _
  have small : 8^k≤x := by
    have := (Nat.le_div_iff_mul_le pos).mp (Nat.lt_of_le_of_lt (Nat.zero_le _) gap)
    rwa [Nat.one_mul] at this
  have less : i<x := by
    by_cases h : x≤i
    · have := divMono h k;omega
    omega
  by_cases e : i/8^(k+1)=x/8^(k+1)
  · exact ⟨k,Nat.le_refl _,gap,e⟩
  have g := divMono (Nat.le_of_lt less) (k+1)
  obtain ⟨m,h,l,r⟩ := highest (k:=k+1) (i:=i) (x:=x) (by omega)
  exact ⟨m,by omega,l,r⟩
termination_by x-k
decreasing_by
  have : k<8^k := O.grows k
  omega

theorem digitBetween {p q : Nat} (lt : p<q) (same : p/8=q/8) :
    O.s (p+1)=O.s p+1 ∧ O.s (p+1)≤O.s q := by
  have step : p%8+1<8 := by omega
  have f : O.s (p+1)=O.s (p/8)+(p%8+1) := by
    rw [show p+1=8*(p/8)+(p%8+1) by omega]
    exact O.digit _ _ step
  have g : O.s p=O.s (p/8)+p%8 := O.s_div _
  have l : O.s q=O.s (q/8)+q%8 := O.s_div _
  rw [same] at f g
  omega

theorem chooseBoundary (align : 64 ∣ C) (early : i<C) (top : C≤x) :
    ∃ m≥2, ∃ B j, 8^m ∣ B ∧ O.s (B-1)+1=O.s B+7*m ∧
      i+1+j=B ∧ j<8^m ∧ B≤x ∧ O.s B≤O.s x := by
  have gap : i/8^2<x/8^2 := by
    obtain ⟨q,eq⟩ := align
    change i/64<x/64
    omega
  obtain ⟨m,hm,lt,same⟩ := highest gap
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at same
  let Q := 8^m
  let p := i/Q
  have pos : 0<Q := O.pow_pos m
  obtain ⟨add,upper⟩ := digitBetween lt same
  have d : i=p*Q+i%Q := by unfold p;rw [Nat.mul_comm,Nat.div_add_mod]
  have lo := Nat.mod_lt i pos
  have e : (p+1)*Q≤x := (Nat.le_div_iff_mul_le pos).mp lt
  have f : O.s ((p+1)*Q)=O.s (p+1) := by
    have g : O.s ((p+1)*Q+0)=O.s (p+1)+O.s 0 := O.prefixSum _ m _ pos
    simpa only [Nat.add_zero,O.s_zero] using g
  refine ⟨m,hm,(p+1)*Q,Q-1-i%Q,⟨p+1,Nat.mul_comm _ _⟩,?_,?_,?_,e,?_⟩
  · have g : O.s (p*Q+(Q-1))=O.s p+O.s (Q-1) :=
      O.prefixSum _ m _ (by change Q-1<Q;omega)
    have h : O.s (Q-1-0)+O.s 0=7*m := O.complement m 0 pos
    rw [Nat.sub_zero,O.s_zero] at h
    rw [f,Nat.succ_mul,show p*Q+Q-1=p*Q+(Q-1) by omega,g]
    change O.s (p+1)=O.s p+1 at add
    omega
  · rw [Nat.succ_mul];omega
  · change Q-1-i%Q<Q;omega
  rw [f]
  have h : O.s x=O.s (x/Q)+O.s (x%Q) := O.splitDigit x m
  change O.s (p+1)≤O.s (x/Q) at upper
  omega

end Classification.Octal.Ascend
