import Classification.Six.Defs

namespace Classification.Six

variable {C i x : Nat}

private theorem divMono {u v : Nat} (g : u≤v) (m : Nat) : u/6^m≤v/6^m := by
  apply (Nat.le_div_iff_mul_le (by exact R.pow_pos m : 0<6^m)).mpr
  exact Nat.le_trans (Nat.div_mul_le_self _ _) g

/-- A separation at order k implies a highest differing digit. -/
theorem highest {i x k : Nat} (gap : i/6^k < x/6^k) :
    ∃ m≥k, i/6^m < x/6^m ∧ i/6^(m+1)=x/6^(m+1) := by
  have pos : 0<6^k := R.pow_pos _
  have small : 6^k≤x := by
    have := (Nat.le_div_iff_mul_le pos).mp (Nat.lt_of_le_of_lt (Nat.zero_le _) gap)
    rwa [Nat.one_mul] at this
  have less : i<x := by
    by_cases h : x≤i
    · have := divMono h k;omega
    omega
  by_cases e : i/6^(k+1)=x/6^(k+1)
  · exact ⟨k,Nat.le_refl _,gap,e⟩
  have g := divMono (Nat.le_of_lt less) (k+1)
  obtain ⟨m,h,l,r⟩ := highest (k:=k+1) (i:=i) (x:=x) (by omega)
  exact ⟨m,by omega,l,r⟩
termination_by x-k
decreasing_by
  have : k<6^k := R.grows k
  omega

theorem digitBetween {p q : Nat} (lt : p<q) (same : p/6=q/6) :
    R.s (p+1)=R.s p+1 ∧ R.s (p+1)≤R.s q := by
  have step : p%6+1<6 := by omega
  have f : R.s (p+1)=R.s (p/6)+(p%6+1) := by
    rw [show p+1=6*(p/6)+(p%6+1) by omega]
    exact R.digit _ _ step
  have g : R.s p=R.s (p/6)+p%6 := R.s_div _
  have l : R.s q=R.s (q/6)+q%6 := R.s_div _
  rw [same] at f g
  omega

theorem chooseBoundary (align : 36 ∣ C) (early : i<C) (top : C≤x) :
    ∃ m≥2, ∃ B j, 6^m ∣ B ∧ R.s (B-1)+1=R.s B+5*m ∧
      i+1+j=B ∧ j<6^m ∧ B≤x ∧ R.s B≤R.s x := by
  have gap : i/6^2<x/6^2 := by
    obtain ⟨q,eq⟩ := align
    change i/36<x/36
    omega
  obtain ⟨m,hm,lt,same⟩ := highest gap
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at same
  let Q := 6^m
  let p := i/Q
  have pos : 0<Q := R.pow_pos m
  obtain ⟨add,upper⟩ := digitBetween lt same
  have d : i=p*Q+i%Q := by unfold p;rw [Nat.mul_comm,Nat.div_add_mod]
  have lo := Nat.mod_lt i pos
  have e : (p+1)*Q≤x := (Nat.le_div_iff_mul_le pos).mp lt
  have f : R.s ((p+1)*Q)=R.s (p+1) := by
    have g : R.s ((p+1)*Q+0)=R.s (p+1)+R.s 0 := R.prefixSum _ m _ pos
    simpa only [Nat.add_zero,R.s_zero] using g
  refine ⟨m,hm,(p+1)*Q,Q-1-i%Q,⟨p+1,Nat.mul_comm _ _⟩,?_,?_,?_,e,?_⟩
  · have g : R.s (p*Q+(Q-1))=R.s p+R.s (Q-1) :=
      R.prefixSum _ m _ (by change Q-1<Q;omega)
    have h : R.s (Q-1-0)+R.s 0=5*m := R.complement m 0 pos
    rw [Nat.sub_zero,R.s_zero] at h
    rw [f,Nat.succ_mul,show p*Q+Q-1=p*Q+(Q-1) by omega,g]
    change R.s (p+1)=R.s p+1 at add
    omega
  · rw [Nat.succ_mul];omega
  · change Q-1-i%Q<Q;omega
  rw [f]
  have h : R.s x=R.s (x/Q)+R.s (x%Q) := R.splitDigit x m
  change R.s (p+1)≤R.s (x/Q) at upper
  omega

variable {m : Nat}

theorem leftDigits (align : 6^m ∣ C) (pos : 0<C) (small : x<6^m) :
    R.s (C-1-x)+R.s x=R.s (C-1) := by
  obtain ⟨q,eq⟩ := align
  have qp : 0<q := by
    by_cases z : q=0
    · rw [z,Nat.mul_zero] at eq;omega
    omega
  have b : C=(q-1)*6^m+6^m := by
    rw [← Nat.succ_mul,show (q-1).succ=q by omega,Nat.mul_comm];exact eq
  have g (r : Nat) (hr : r<6^m) : R.s (C-1-r)+R.s r=R.s (q-1)+5*m := by
    have t : R.s (6^m-1-r)+R.s r=5*m := R.complement m r hr
    have f : R.s ((q-1)*6^m+(6^m-1-r))=R.s (q-1)+R.s (6^m-1-r) :=
      R.prefixSum (q-1) m _ (by change _<6^m;omega)
    rw [show C-1-r=(q-1)*6^m+(6^m-1-r) by omega,f,Nat.add_assoc,t]
  have e := g 0 (Nat.pow_pos (by decide))
  rw [Nat.sub_zero,R.s_zero,Nat.add_zero] at e
  exact (g x small).trans e.symm

theorem rightDigits (align : 6^m ∣ C) (small : x<6^m) :
    R.s (C+x)=R.s C+R.s x := by
  obtain ⟨q,eq⟩ := align
  have g : R.s (q*6^m+0)=R.s q+R.s 0 := R.prefixSum q m 0 (R.pow_pos _)
  rw [R.s_zero,Nat.add_zero,Nat.add_zero] at g
  rw [eq,Nat.mul_comm _ q,g];exact R.prefixSum q m _ small

theorem Boundary.div (b : Boundary C m) : 36 ∣ C :=
  Nat.dvd_trans (Nat.pow_dvd_pow 6 b.order) b.align

theorem Tagged.shift {a c : Nat} (align : 36 ∣ C) (g : Tagged a c 0 (C+i) (C+x)) :
    Tagged a c 0 i x := by
  unfold Tagged side phase at *
  rw [show (C+i)%2=i%2 by omega] at g
  split at g <;> split <;> omega

end Classification.Six
