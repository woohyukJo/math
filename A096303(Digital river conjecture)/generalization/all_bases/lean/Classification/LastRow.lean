import Classification.Transport

namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)
local notation "b" => R.b
local notation "D" => R.D

variable {k d u x y h a i r n : Nat} {w : Int}

/-- The monotonicity needed here is along an orbit. No monotonicity
    of T as a function of the starting point is used. -/
theorem crossUnique (g : Gate.Cross R k d u x) (f : Gate.Cross R k d u y) : x=y := by
  obtain ⟨t,⟨i,rfl⟩,ht,et⟩ := g
  obtain ⟨s,⟨j,rfl⟩,hs,es⟩ := f
  have bound (m n v : Nat)
      (out : R.T d (Radix.iter (R.T d) m u)=b^k+v)
      (lt : Radix.iter (R.T d) n u<b^k) : n≤m := by
    by_cases le : n≤m
    · exact le
    have eq : n=m+1+(n-(m+1)) := by omega
    have low := R.iterLower d (b^k+v) (n-(m+1))
    rw [eq,Radix.iter_add,Radix.iter_add _ m 1] at lt
    change Radix.iter (R.T d) (n-(m+1)) (R.T d (Radix.iter (R.T d) m u)) < b^k at lt
    rw [out] at lt
    omega
  have := bound i j x et hs
  have := bound j i y es ht
  rw [show i=j by omega] at et
  omega

def output (h a : Nat) (w : Int) : Nat :=
  if w<0 then (-1-w).toNat else ((b^h:Nat)-1-w-R.s w.toNat-a+(D*h:Nat) : Int).toNat

theorem endFormula (s : Setup R h a u) (last : i+1=b^h)
    (p : Run R h a u i r w) (small : trial R h a i w<(b^h:Nat)) :
    Gate.Cross R (h+h) (drift R h a) u (output R h a w) := by
  unfold output
  split
  next neg => exact (lastNegative R s last p neg).1
  next nonneg =>
    have g : 0≤w := by omega
    have dig := R.complement h 0 (R.pow_pos _)
    rw [R.s_zero,Nat.add_zero,Nat.sub_zero,show b^h-1=i by omega] at dig
    have t := (lastPositive R s last p g small).1
    rw [trial,if_pos g,dig] at t
    rw [show ((b^h:Nat)-1-w-R.s w.toNat-a+(D*h:Nat) : Int)=
      (b^h:Nat)-1-(w+R.s w.toNat+a-(D*h:Nat)) by omega]
    exact t

theorem identify (s : Setup R h a u) (last : i+1=b^h)
    (p : Run R h a u i r w) (small : trial R h a i w<(b^h:Nat))
    (hit : Passes R h a u n x) : x=output R h a w :=
  crossUnique R hit.2.2.2.1 (endFormula R s last p small)

/-- Every crossing admits a comparison path and the exact output
    formula at its last assigned row. -/
theorem recover (s : Setup R h a u) (hit : Passes R h a u n x) :
    ∃ r≤b^h, ∃ w, Run R h a u (b^h-1) r w ∧ trial R h a (b^h-1) w<(b^h:Nat) ∧
      x=output R h a w := by
  have := R.pow_pos h
  have hi : b^h-1<b^h := by omega
  obtain ⟨j,lim,z,t⟩ := visit R s hi
  obtain ⟨r,w,_,upper,p,small⟩ := ready R s hi t
  exact ⟨r,by omega,w,p,small,identify R s (by omega) p small hit⟩

end Classification.Clock
