import Classification.Six.Signed.Defs

namespace Classification.Six.Signed

/-- Sum of the digit sums at 0 through t−1. -/
def digitTotal : Nat → Nat
  | 0 => 0
  | i+1 => digitTotal i + R.s i

/-- Twice the contribution of the last r digits has quadratic term r²−r. -/
theorem digitTail (q r : Nat) (hr : r≤6) :
    2*digitTotal (6*q+r)+r=2*digitTotal (6*q)+r*(2*R.s q)+r*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : R.s (6*q+r)=R.s q+r := R.digit q r hr
    have := ih (by omega)
    rw [← Nat.add_assoc (6*q) r 1,digitTotal,e,Nat.succ_mul r,Nat.succ_mul r,
      Nat.mul_succ r]
    omega

theorem digitGroup (q : Nat) :
    2*digitTotal (6*q)=6*(2*digitTotal q)+30*q := by
  induction q with
  | zero => simp [digitTotal]
  | succ q ih =>
    have := digitTail q 6 (Nat.le_refl _)
    rw [Nat.mul_succ 6 q,Nat.mul_succ 30 q,show digitTotal (q+1)=digitTotal q+R.s q from rfl]
    omega

/-- The two induction bounds for q and q+1 contribute with
    multiplicities 6−r and r. -/
private theorem interpolate {u q r : Nat} (hr : r≤6)
    (left : 2*digitTotal q≤5*u*q)
    (right : 0<r → 2*digitTotal (q+1)≤5*u*(q+1)) :
    6*(2*digitTotal q)+r*(2*R.s q)≤6*(5*u*q)+r*(5*u) := by
  by_cases zero : r=0
  · rw [zero,Nat.zero_mul,Nat.zero_mul];omega
  have a := Nat.mul_le_mul_left (6-r) left
  have b := Nat.mul_le_mul_left r (right (by omega))
  have := Nat.mul_le_mul_right (5*u*q) hr
  rw [Nat.sub_mul,Nat.sub_mul] at a
  rw [digitTotal,Nat.mul_add 2,Nat.mul_succ (5*u),Nat.mul_add r,Nat.mul_add r] at b
  omega

theorem average {u t : Nat} (lt : t≤6^u) : 2*digitTotal t≤5*u*t := by
  induction u generalizing t with
  | zero =>
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
    · exact Nat.le_refl _
    rw [digitTotal,digitTotal,R.s_zero];omega
  | succ u ih =>
    rw [Nat.pow_succ] at lt
    let q := t/6
    let r := t%6
    have eq : 6*q+r=t := Nat.div_add_mod t 6
    have rem : r≤6 := by unfold r;omega
    have line := interpolate (q:=q) rem (ih (by omega)) (fun h => ih (by omega))
    have tail := digitTail q r rem
    rw [digitGroup] at tail
    have := Nat.mul_le_mul_right r rem
    rw [← eq,Nat.mul_succ 5,Nat.add_mul,Nat.mul_add (5*u),Nat.mul_left_comm (5*u) 6 q,
      Nat.mul_comm (5*u) r]
    omega



/-- The reverse clock spends 5j − s(t) on step t after a boundary.
    Record the cumulative difference from the worst input cost. -/
private def reset (C : Int) (u j t : Nat) :=
  if t≤6^u then 6^u+digitTotal t-(5*(j:Int)-5*(u:Int)-C).toNat*t else 0

variable {C : Int} {u j t : Nat}

private theorem resetBound (h : 15*(u:Int)+2*C+2≤10*(j:Int)) (t : Nat) :
    reset C u j t≤6^u-t := by
  unfold reset
  split
  next ht =>
    have a := average ht
    have rate : 5*u+2≤2*(5*(j:Int)-5*(u:Int)-C).toNat := by omega
    have g := Nat.mul_le_mul_right t rate
    rw [Nat.add_mul,Nat.mul_assoc 2] at g
    omega
  omega

private theorem resetStep (h : 15*(u:Int)+2*C+2≤10*(j:Int))
    (pos : 0<reset C u j t) :
    (reset C u j t:Int)+R.s t+5*u+C≤(reset C u j (t+1):Int)+5*j := by
  have bound := resetBound h t
  have lt : t+1≤6^u := by omega
  unfold reset at pos ⊢
  rw [if_pos (Nat.le_of_lt lt)] at pos ⊢
  rw [if_pos lt,digitTotal,Nat.mul_succ]
  omega

/-- Increase the coefficient by one using a variable allowance at
    each reverse boundary. Away from the boundary the nonzero prefix
    of the clock pays for the extra unit. -/
theorem boost {C : Int} {H u j v : Nat} (hu : 1≤u) (hj : u<j) (hv : j≤v)
    (h : 15*(u:Int)+2*C+2 ≤ 10*(j:Int))
    (size : 5*v+C.toNat+2 < 6^(v-j))
    (r : R.Rev (C-1) H (6^u) false) : R.Rev C H (6^v) false := by
  intro c hc
  let Q := 6^u
  let N := 6^j
  let L := 5*v+C.toNat
  have pos : 0<N := R.pow_pos j
  have fit : Q≤N := R.pow_mono (Nat.le_of_lt hj)
  have r' (a : Nat) := r (c-(a+1:Nat)) (by omega)
  let f (a : Nat) := Classical.choose (r' a)
  have hf (a i : Nat) := Classical.choose_spec (r' a) i
  let k := fun i => R.s (i/N)-1
  let g := fun i => if i<N then Q+(N-i)*L else max (f (k i) (i%N)) (reset C u j (N-i%N))
  have m (i : Nat) : i%N<N := Nat.mod_lt _ pos
  have top (i : Nat) : g i ≤ Q+(N-i)*L := by
    have cap : f (k i) (i%N)≤Q := (hf (k i) (i%N)).2.1
    have : reset C u j (N-i%N)≤Q := Nat.le_trans (resetBound h _) (Nat.sub_le _ _)
    unfold g
    split <;> omega
  have bound (i : Nat) : g i ≤ 6^v := by
    have d := Nat.mul_le_mul_left N (Nat.le_of_lt size)
    rw [show 5*v+C.toNat+2=L+2 by rfl,Nat.mul_add,Nat.mul_comm N L] at d
    have e : N*6^(v-j)=6^v := by unfold N;rw [← Nat.pow_add,Nat.add_sub_of_le hv]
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
    have l : R.s x≤5*v := R.lowInclusive (by omega : 1≤v) (Nat.le_trans hx (bound _))
    unfold g
    rw [if_pos early,show N-i=N-(i+1)+1 by omega,Nat.succ_mul]
    unfold L ZeroCycle.Short.Radix.F at *
    omega
  have xq : x≤Q := by
    have := top (i+1)
    rw [Nat.sub_eq_zero_of_le (by omega : N≤i+1),Nat.zero_mul] at this
    omega
  have small (t : Nat) (ht : i%N+t+1=N) (xt : x≤reset C u j t) (rt : 0<reset C u j t) :
      (R.F x:Int)+c ≤ (g i:Int)+R.s i := by
    have step := resetStep h rt
    have cost : 1+R.s (i%N)≤R.s i := R.costMod (p:=j) (by change N≤i;omega)
    have eq : R.s (N-1-i%N)+R.s (i%N)=5*j := R.complement j _ (m i)
    rw [show N-1-i%N=t by omega] at eq
    have dx : R.s x≤5*u := R.lowInclusive hu xq
    unfold g ZeroCycle.Short.Radix.F
    rw [if_neg early,show N-i%N=t+1 by omega]
    omega
  by_cases last : i%N+1=N
  · have q : reset C u j 0=Q := by simp [reset,digitTotal,Q]
    have positive : 0<Q := R.pow_pos _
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
  · have e := R.s_pos (i/N) ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.one_mul];omega))
    have d : k i+1=R.s (i/N) := by unfold k;omega
    have q := (hf (k i) (i%N)).2.2 _ sm (by intro;contradiction)
    change (R.F x:Int)+(c-((k i+1:Nat):Int)) ≤ (f (k i) (i%N):Int)+R.s (i%N) at q
    have eq : R.s i=R.s (i/N)+R.s (i%N) := R.splitDigit i j
    unfold g
    rw [if_neg early]
    omega
  have := m i
  exact small (N-(i%N+1)) (by omega) (by omega) (by omega)

private theorem one : R.Rev 1 36 (6^4) false :=
  R.revMono ReverseWord.revOne (by decide) (by decide) (by decide)

theorem twoSharp : R.Rev 2 36 (6^10) false :=
  boost (u:=4) (j:=7) (by decide) (by decide) (by decide) (by decide) (by decide) one

private theorem stage3 : R.Rev 3 36 (6^19) false :=
  boost (u:=10) (j:=16) (by decide) (by decide) (by decide) (by decide) (by decide) twoSharp

private theorem stage4 : R.Rev 4 36 (6^33) false :=
  boost (u:=19) (j:=30) (by decide) (by decide) (by decide) (by decide) (by decide) stage3

private theorem stage5 : R.Rev 5 36 (6^55) false :=
  boost (u:=33) (j:=51) (by decide) (by decide) (by decide) (by decide) (by decide) stage4

private theorem stage6 : R.Rev 6 36 (6^88) false :=
  boost (u:=55) (j:=84) (by decide) (by decide) (by decide) (by decide) (by decide) stage5

theorem sevenSharp : R.Rev 7 36 (6^138) false :=
  boost (u:=88) (j:=134) (by decide) (by decide) (by decide) (by decide) (by decide) stage6

theorem two : R.Rev 2 36 (6^26) false :=
  R.revMono twoSharp (by decide) (by decide) (R.pow_mono (by decide : 10≤26))

theorem seven : R.Rev 7 36 (6^250) false :=
  R.revMono sevenSharp (by decide) (by decide) (R.pow_mono (by decide : 138≤250))

end Classification.Six.Signed
