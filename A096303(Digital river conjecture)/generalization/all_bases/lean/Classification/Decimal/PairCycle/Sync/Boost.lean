import Classification.Decimal.PairCycle.Sync.Average

namespace Classification.Decimal.PairCycle.Sync

/-- The reverse clock spends 9j − s(t) on step t after a boundary.
    Record the cumulative difference from the worst input cost. -/
private def reset (C : Int) (u j t : Nat) :=
  if t≤10^u then 10^u+digitTotal t-(9*(j:Int)-9*(u:Int)-C).toNat*t else 0

variable {C : Int} {u j t : Nat}

private theorem resetBound (h : 27*(u:Int)+2*C+2≤18*(j:Int)) (t : Nat) :
    reset C u j t≤10^u-t := by
  unfold reset
  split
  next ht =>
    have a := average ht
    have rate : 9*u+2≤2*(9*(j:Int)-9*(u:Int)-C).toNat := by omega
    have g := Nat.mul_le_mul_right t rate
    rw [Nat.add_mul,Nat.mul_assoc 2] at g
    omega
  omega

private theorem resetStep (h : 27*(u:Int)+2*C+2≤18*(j:Int))
    (pos : 0<reset C u j t) :
    (reset C u j t:Int)+D.s t+9*u+C≤(reset C u j (t+1):Int)+9*j := by
  have bound := resetBound h t
  have lt : t+1≤10^u := by omega
  unfold reset at pos ⊢
  rw [if_pos (Nat.le_of_lt lt)] at pos ⊢
  rw [if_pos lt,digitTotal,Nat.mul_succ]
  omega

/-- Increase the coefficient by one using a variable allowance at
    each reverse boundary. Away from the boundary the nonzero prefix
    of the clock pays for the extra unit. -/
theorem boost {C : Int} {H u j v : Nat} (hu : 1≤u) (hj : u<j) (hv : j≤v)
    (h : 27*(u:Int)+2*C+2 ≤ 18*(j:Int))
    (size : 9*v+C.toNat+2 < 10^(v-j))
    (r : D.Rev (C-1) H (10^u) false) : D.Rev C H (10^v) false := by
  intro c hc
  let Q := 10^u
  let N := 10^j
  let L := 9*v+C.toNat
  have pos : 0<N := D.pow_pos j
  have fit : Q≤N := D.pow_mono (Nat.le_of_lt hj)
  have r' (a : Nat) := r (c-(a+1:Nat)) (by omega)
  let f (a : Nat) := Classical.choose (r' a)
  have hf (a i : Nat) := Classical.choose_spec (r' a) i
  let k := fun i => D.s (i/N)-1
  let g := fun i => if i<N then Q+(N-i)*L else max (f (k i) (i%N)) (reset C u j (N-i%N))
  have m (i : Nat) : i%N<N := Nat.mod_lt _ pos
  have top (i : Nat) : g i ≤ Q+(N-i)*L := by
    have cap : f (k i) (i%N)≤Q := (hf (k i) (i%N)).2.1
    have : reset C u j (N-i%N)≤Q := Nat.le_trans (resetBound h _) (Nat.sub_le _ _)
    unfold g
    split <;> omega
  have bound (i : Nat) : g i ≤ 10^v := by
    have d := Nat.mul_le_mul_left N (Nat.le_of_lt size)
    rw [show 9*v+C.toNat+2=L+2 by rfl,Nat.mul_add,Nat.mul_comm N L] at d
    have e : N*10^(v-j)=10^v := by unfold N;rw [← Nat.pow_add,Nat.add_sub_of_le hv]
    rw [e] at d
    have l := Nat.mul_le_mul_right L (Nat.sub_le N i)
    rw [Nat.mul_comm N L] at l
    have := top i
    omega
  refine ⟨g,fun i => ⟨?_,bound i,?_⟩⟩
  · have a := hf (k i) (i%N)
    have t : H≤f (k i) (i%N) := a.1
    have y : H≤Q := Nat.le_trans a.1 a.2.1
    unfold g
    split <;> omega
  intro x hx _
  by_cases early : i<N
  · have a := top (i+1)
    have l : D.s x≤9*v := D.lowInclusive (by omega : 1≤v) (Nat.le_trans hx (bound _))
    unfold g
    rw [if_pos early,show N-i=N-(i+1)+1 by omega,Nat.succ_mul]
    unfold L ZeroCycle.Short.Radix.F at *
    omega
  have xq : x≤Q := by
    have := top (i+1)
    rw [Nat.sub_eq_zero_of_le (by omega : N≤i+1),Nat.zero_mul] at this
    omega
  have small (t : Nat) (ht : i%N+t+1=N) (xt : x≤reset C u j t) (rt : 0<reset C u j t) :
      (D.F x:Int)+c ≤ (g i:Int)+D.s i := by
    have step := resetStep h rt
    have cost : 1+D.s (i%N)≤D.s i := D.costMod (p:=j) (by change N≤i;omega)
    have eq : D.s (N-1-i%N)+D.s (i%N)=9*j := D.complement j _ (m i)
    rw [show N-1-i%N=t by omega] at eq
    have dx : D.s x≤9*u := D.lowInclusive hu xq
    unfold g ZeroCycle.Short.Radix.F
    rw [if_neg early,show N-i%N=t+1 by omega]
    omega
  by_cases last : i%N+1=N
  · have q : reset C u j 0=Q := by simp [reset,digitTotal,Q]
    have positive : 0<Q := D.pow_pos _
    exact small 0 (by omega) (by omega) (by omega)
  have dv : (i+1)/N=i/N := by
    have e := Nat.div_add_mod i N
    have := m i
    apply Nat.le_antisymm _ ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm];omega))
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.succ_mul,Nat.mul_comm (i/N)]
    omega
  have rem : (i+1)%N=i%N+1 := by
    have := m i
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1<N)]
  have a : k (i+1)=k i := by unfold k;rw [dv]
  unfold g at hx
  rw [if_neg (by omega : ¬i+1<N),rem,a] at hx
  by_cases sm : x≤f (k i) (i%N+1)
  · have e := D.s_pos (i/N) ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.one_mul];omega))
    have d : k i+1=D.s (i/N) := by unfold k;omega
    have q := (hf (k i) (i%N)).2.2 _ sm (by intro;contradiction)
    change (D.F x:Int)+(c-((k i+1:Nat):Int)) ≤ (f (k i) (i%N):Int)+D.s (i%N) at q
    have eq : D.s i=D.s (i/N)+D.s (i%N) := D.splitDigit i j
    unfold g
    rw [if_neg early]
    omega
  have := m i
  exact small (N-(i%N+1)) (by omega) (by omega) (by omega)

end Classification.Decimal.PairCycle.Sync
