import Classification.Decimal.Path

namespace Classification.Decimal.Ascend
variable {c C K i x y r : Nat}

/-- K is the digit weight lost on carrying into C. -/
structure Boundary (C K : Nat) : Prop where
  above : ∀ x<100, D.s (C+x)=D.s C+D.s x
  room : 18≤K → 100≤C
  below : 18≤K → ∀ r<100, D.s (C-1-r)+D.s r+1=D.s C+K
  multiple : K%9=0

theorem zero : Boundary 0 0 := by
  refine ⟨?_,by omega,by intro;omega,by decide⟩
  intro x _
  rw [Nat.zero_add,D.s_zero,Nat.zero_add]

theorem boundary (align : 100 ∣ C) (pos : 0<C) (drop : D.s (C-1)+1=D.s C+K) :
    Boundary C K := by
  obtain ⟨q,eq⟩ := align
  have high : 100≤C := by omega
  refine ⟨?_,fun _ => high,?_,?_⟩
  · intro x hx
    have g : D.s (q*100+x)=D.s q+D.s x := D.prefixSum q 2 _ hx
    have h : D.s (q*100+0)=D.s q+D.s 0 := D.prefixSum q 2 _ (by decide)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at h
    rw [show C=q*100 by omega,h,g]
  · intro _ r hr
    have h (z : Nat) (hz : z<100) : D.s (C-1-z)+D.s z=D.s (q-1)+18 := by
      have g : D.s (99-z)+D.s z=18 := D.complement 2 _ hz
      have f : D.s ((q-1)*100+(99-z))=D.s (q-1)+D.s (99-z) :=
        D.prefixSum (q-1) 2 _ (by change _<100;omega)
      rw [show C-1-z=(q-1)*100+(99-z) by omega,f,Nat.add_assoc,g]
    have e := h 0 (by decide)
    rw [Nat.sub_zero,D.s_zero] at e
    have := h r hr
    omega
  have := residue C
  have := residue (C-1)
  omega

theorem repairPhase (ph : allowed c i x=true)
    (eq : x+D.s x+c+1+r=D.s i) (carry : K%9=0)
    (e : y+r+D.s r+D.s (i+1)+2=K+c) : allowed c (i+2) y=true := by
  have := residue x
  have := residue i
  have := residue r
  have := residue (i+1)
  simp only [allowed,decide_eq_true_eq] at *
  omega

end Classification.Decimal.Ascend
