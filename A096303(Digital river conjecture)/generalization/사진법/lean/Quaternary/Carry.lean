import Quaternary.Signed
namespace Quaternary

/-- A strict checkpoint crosses a boundary C=(p+1)4^k.
    We only need a lower bound on s(v) on the right of the boundary. -/
theorem separate (m d : Nat) (hd : d ≤ 3) (i v : Nat) (hlt : i < v) (hv : v < d*4^m) :
    ∃ k p : Nat, p*4^k ≤ i ∧ i < (p+1)*4^k ∧ (p+1)*4^k ≤ v ∧
      (p+1)*4^k+4^k ≤ d*4^m ∧ s (p+1) = s p + 1 ∧ s p + 1 ≤ s v := by
  induction m generalizing i v with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at hv
    refine ⟨0,i,?_⟩
    simp only [Nat.pow_zero,Nat.mul_one,small (i+1) (by omega),small i (by omega),small v (by omega)]
    simp; omega
  | succ m ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at hv ⊢
    by_cases h : i/4 = v/4
    · refine ⟨0,i,?_⟩
      have a := s_eq i
      have b := s_eq v
      have c := s_eq (i+1)
      rw [show (i+1)/4=i/4 by omega] at c
      rw [← h] at b
      simp only [Nat.pow_zero,Nat.mul_one]
      omega
    obtain ⟨k,p,lo,hi,r,b,hp,hs⟩ := ih (i/4) (v/4) (by omega) (by omega)
    refine ⟨k+1,p,?_⟩
    have := s_eq v
    rw [Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    omega

/-- Maximum left displacement at clock C-j. A run stops as soon as
    the checkpoint is recovered, so we only need updates on the left. -/
structure Guard (k : Nat) (f : Nat → Nat) : Prop where
  width : ∀ j < 3*k, f j ≤ 4^k
  inject : ∀ j < 3*k, 3*k ≤ f j + 2 + s j
  step : ∀ j, j+1 < 3*k → ∀ x < f (j+1), F x ≤ f j + s j
  after : ∀ x < f 0, 3*k ≤ F x + 1 →
    let y := F x - 3*k
    y+1 < 4^k ∧ (4 ≤ k ∨ (3*k ≤ F x ∧ F y + 4 ≤ 3*k)) ∧
    (3*k < F y + 2 → F y + 1 - 3*k < 4^k ∧ F (F y+1-3*k) + 6 ≤ 3*k)

theorem leftDigits {p k t : Nat} (ht : p*4^k ≤ t) (hc : t < (p+1)*4^k) :
    s t + s ((p+1)*4^k-1-t) = s p + 3*k := by
  have b := block p k ((p+1)*4^k-1-t) (by rw [Nat.succ_mul] at *; omega)
  rw [show (p+1)*4^k - 1 - ((p+1)*4^k-1-t) = t by omega] at b
  exact b

def Follows (v : Nat → Nat) (l : Nat) := ∀ i, l ≤ i → v (i+1) = F (v i) + 1 - s i

def Safe (v : Nat → Nat) (a b : Nat) :=
  ∀ t, a ≤ t → t < b → s t ≤ F (v t)+1

theorem prepend {v : Nat → Nat} {t b : Nat} (h : s t ≤ F (v t)+1)
    (hs : Safe v (t+1) b) : Safe v t b := by
  intro i hi hj
  by_cases he : i = t
  · exact he.symm ▸ h
  exact hs i (by omega) hj

structure Corner (k C : Nat) (v : Nat → Nat) : Prop where
  left : ∀ j, j < 4^k → ∀ x, x < 4^k → v (C+j)+1+x=C →
    F x + 1 + s j ≤ C+3*k →
    s (C+j) ≤ F (v (C+j))+1 ∧ v (C+(j+1))+F x+1+s j=C+3*k
  right : ∀ j, j < 4^k → ∀ x, x < 4^k → v (C+j)=C+x → s j ≤ C →
    s (C+j) ≤ F (v (C+j))+1 ∧ v (C+(j+1))+s j=C+F x+1

theorem corner {k p l C : Nat} {v : Nat → Nat} (hp : s (p+1)=s p+1)
    (hs : Follows v l) (hl : l ≤ C) (hc : C=(p+1)*4^k) : Corner k C v := by
  have clock (j : Nat) (hj : j<4^k) : s (C+j)=s p+1+s j := by
    rw [hc,s_prefix _ _ _ hj,hp]
  have eq : C=p*4^k+4^k := by rw [hc,Nat.succ_mul]
  constructor
  · intro j hj x hx e h
    have d := leftDigits (p := p) (k := k) (t := v (C+j)) (by omega) (by omega)
    rw [← hc,show C-1-v (C+j)=x by omega] at d
    have c := clock j hj
    rw [← Nat.add_assoc,hs (C+j) (by omega)]
    unfold F at *
    omega
  intro j hj x hx e h
  have d := clock x hx
  rw [← e] at d
  have c := clock j hj
  rw [← Nat.add_assoc,hs (C+j) (by omega)]
  unfold F at *
  omega

def Restored (k C : Nat) (v : Nat → Nat) (j : Nat) :=
  ∃ t, C+j ≤ t ∧ t ≤ C+4^k ∧ t ≤ v t ∧ Safe v (C+j) t

theorem prev {k C : Nat} {v : Nat → Nat} (j : Nat) (s : s (C+j) ≤ F (v (C+j))+1)
    (r : Restored k C v (j+1)) : Restored k C v j := by
  obtain ⟨t,l,b,c,d⟩ := r
  exact ⟨t,by omega,b,c,prepend s d⟩

theorem doneAt {k C : Nat} {v : Nat → Nat} (j : Nat) (b : j ≤ 4^k)
    (h : C+j ≤ v (C+j)) : Restored k C v j :=
  ⟨_,Nat.le_refl _,by omega,h,fun i l r => by omega⟩

end Quaternary
