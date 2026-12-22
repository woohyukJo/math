import Classification.Seven.Early.Stage

namespace Classification.Seven.Early

variable {n c a d q l w i x j v : Nat}

/-- An actual hit in the indicated interval, relative to the same
    initial path throughout the construction. -/
def Land (n i x d l q : Nat) :=
  ∃ j y, d*7^n≤j ∧ j≤l*7^n ∧ q*7^n≤y ∧ Path 3 i x j y

def Turn (n i x d q : Nat) :=
  ∃ j v, j≤2 ∧ Path 3 i x (d*7^n+j) (q*7^n+v)

theorem move {J : Nat} (tag : Tagged 3 0 i x)
    (p : Path 3 i x (d*7^n+j) (q*7^n+v))
    (co : balanced 3 a d q=true) (clk : clean d l=true) (space : clean q w=true)
    (time : J≤l*7^n) (rule : Tagged a 0 j v → Hit a j v J (w*7^n)) :
    Land n i x d (d+l) (q+w) := by
  obtain ⟨k,z,b,h,r⟩ :=
    transfer co clk space time (Nat.le_refl _) (p.tag tag) rule
  have := r.order
  rw [← Nat.add_mul] at h
  exact ⟨k,z,by omega,by rw [Nat.add_mul];omega,h,p.trans r⟩

theorem rush (hn : 3≤n) (tag : Tagged 3 0 i x) (t : Turn n i x d q)
    (co : balanced 3 4 d q=true) (clk : clean d l=true) (space : clean q w=true)
    (len : 0<w ∧ w<7*l) :
    Land n i x d (d+l) (q+w) := by
  obtain ⟨j,v,early,p⟩ := t
  have eq : 7^n=7*7^(n-1) := by rw [← Nat.pow_succ',show (n-1).succ=n by omega]
  have sz : 49≤7^(n-1) := R.pow_mono (by omega : 2≤n-1)
  have fit : w*7^(n-1)+2≤l*7^n := by
    have a := Nat.mul_le_mul_right (7^(n-1)) len.2
    rw [Nat.succ_mul, Nat.mul_comm 7 l,Nat.mul_assoc,← eq] at a
    omega
  apply move tag p co clk space fit
  intro ph
  have a := Fast.four (div49 w (by omega : 2≤n-1))
    (Nat.mul_pos len.1 (by omega)) early ph
  rw [Nat.mul_left_comm 7 w,← eq] at a
  exact a

def Stage (m : Nat) :=
  ∀ ⦃i x⦄, i≤2 → Tagged 3 0 i x → Hit 3 i x (3*7^(m-1)) (7^m)

theorem follow (_hn : 3≤n) (tag : Tagged 3 0 i x) (t : Turn n i x d q)
    (co : balanced 3 3 d q=true) (clk : clean d 3=true) (space : clean q 7=true)
    (small : Stage (n+1)) :
    Land n i x d (d+3) (q+7) := by
  obtain ⟨j,v,time,p⟩ := t
  apply move tag p co clk space (Nat.le_refl _)
  intro ph
  have g := small time ph
  rw [Nat.pow_succ'] at g
  exact g

end Classification.Seven.Early
