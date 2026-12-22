import Ternary.Signed
namespace Ternary

/-- A strict checkpoint crosses a boundary C=(p+1)3^k.
    We only need a lower bound on s(v) on the right of the boundary. -/
theorem separate (m d : Nat) (hd : d ≤ 2) (i v : Nat) (hlt : i < v) (hv : v < d*3^m) :
    ∃ k p : Nat, p*3^k ≤ i ∧ i < (p+1)*3^k ∧ (p+1)*3^k ≤ v ∧
      (p+1)*3^k+3^k ≤ d*3^m ∧ s (p+1) = s p + 1 ∧ s p + 1 ≤ s v := by
  induction m generalizing i v with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at hv
    have hi : i = 0 := by omega
    have hv' : v = 1 := by omega
    subst i; subst v
    refine ⟨0,0,?_⟩
    simp [s_zero,small 1 (by decide)]
    omega
  | succ m ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at hv ⊢
    by_cases h : i/3 = v/3
    · refine ⟨0,i,?_⟩
      have a := s_eq i
      have b := s_eq v
      have c := s_eq (i+1)
      rw [show (i+1)/3=i/3 by omega] at c
      rw [← h] at b
      simp only [Nat.pow_zero,Nat.mul_one]
      omega
    obtain ⟨k,p,lo,hi,r,b,hp,hs⟩ := ih (i/3) (v/3) (by omega) (by omega)
    refine ⟨k+1,p,?_⟩
    have := s_eq v
    rw [Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    omega

/-- Maximum left displacement at clock C-j. A run stops as soon as
    the checkpoint is recovered, so we only need updates on the left. -/
structure Guard (k : Nat) (f : Nat → Nat) : Prop where
  width : ∀ j < 2*k, f j ≤ 3^k
  inject : ∀ j < 2*k, 2*k ≤ f j + 2 + s j
  step : ∀ j, j+1 < 2*k → ∀ x < f (j+1), F x ≤ f j + s j
  after : ∀ x < f 0, 2*k ≤ F x → F x - 2*k < 3^k ∧ F (F x - 2*k) + 4 ≤ 2*k

theorem leftDigits {p k t : Nat} (ht : p*3^k ≤ t) (hc : t < (p+1)*3^k) :
    s t + s ((p+1)*3^k-1-t) = s p + 2*k := by
  have b := block p k ((p+1)*3^k-1-t) (by rw [Nat.succ_mul] at *; omega)
  rw [show (p+1)*3^k - 1 - ((p+1)*3^k-1-t) = t by omega] at b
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

theorem carryEnd {k p : Nat} {f v : Nat → Nat} (hk : 2 ≤ k) (g : Guard k f)
    (hp : s (p+1) = s p+1) {l : Nat} (hs : Follows v l) (C : Nat) (hl : l ≤ C) (hc : C = (p+1)*3^k)
    (hb : C ≤ v C + f 0) :
    ∃ i, C ≤ i ∧ i ≤ C+2 ∧ i ≤ v i ∧ Safe v C i := by
  by_cases he : C ≤ v C
  · exact ⟨C, by omega, by omega, he,fun t ht hu => by omega⟩
  have ht : 2 < 3^k := by
    have h : 3^2 ≤ 3^k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hC : s C = s p + 1 := by simpa [← hc,hp,s_zero] using s_prefix (p+1) k 0 (by omega)
  have hC' : s (C+1) = s p+2 := by
    rw [hc,s_prefix _ _ _ (by omega),hp,small 1 (by decide)]
  have eq : C = p*3^k+3^k := by rw [hc,Nat.succ_mul]
  have w := g.width 0 (by omega)
  have d := leftDigits (p := p) (k := k) (t := v C) (by omega) (by omega)
  rw [← hc] at d
  let x := C-1-v C
  have E : F (v C)+1+F x = C+s p+2*k := by unfold F x; omega
  have B : s C ≤ F (v C)+1 := by
    have := s_le_self p
    have hm := Nat.le_mul_of_pos_right p (by omega : 0 < 3^k)
    unfold F
    omega
  have A : v (C+1) + F x = C+2*k-1 := by rw [hs C hl]; omega
  by_cases h1 : C+1 ≤ v (C+1)
  · exact ⟨C+1,by omega,by omega,h1,prepend B (fun i h h' => by omega)⟩
  have par := parity x
  obtain ⟨hy,hy'⟩ := g.after x (by unfold x; omega) (by omega)
  have dy := leftDigits (p := p) (k := k) (t := v (C+1)) (by omega) (by omega)
  rw [← hc,show C-1-v (C+1) = F x - 2*k by omega] at dy
  have B' : s (C+1) + (C+2) ≤ F (v (C+1))+1 := by
    unfold F at *
    omega
  refine ⟨C+2,by omega,by omega,?_,prepend B (prepend (by omega) (fun i h h' => by omega))⟩
  rw [hs (C+1) (by omega)]
  omega

end Ternary
