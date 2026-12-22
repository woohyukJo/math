import Quinary.Signed
namespace Quinary

/-- A strict checkpoint crosses a boundary C=(p+1)5^k.
    We only need a lower bound on s(v) on the right of the boundary. -/
theorem separate (m d : Nat) (hd : d ≤ 4) (i v : Nat) (hlt : i < v) (hv : v < d*5^m) :
    ∃ k p : Nat, p*5^k ≤ i ∧ i < (p+1)*5^k ∧ (p+1)*5^k ≤ v ∧
      (p+1)*5^k+5^k ≤ d*5^m ∧ s (p+1) = s p + 1 ∧ s p + 1 ≤ s v := by
  induction m generalizing i v with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at hv
    refine ⟨0,i,?_⟩
    simp only [Nat.pow_zero,Nat.mul_one,small (i+1) (by omega),small i (by omega),small v (by omega)]
    simp; omega
  | succ m ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at hv ⊢
    by_cases h : i/5 = v/5
    · refine ⟨0,i,?_⟩
      have a := s_eq i
      have b := s_eq v
      have c := s_eq (i+1)
      rw [show (i+1)/5=i/5 by omega] at c
      rw [← h] at b
      simp only [Nat.pow_zero,Nat.mul_one]
      omega
    obtain ⟨k,p,lo,hi,r,b,hp,hs⟩ := ih (i/5) (v/5) (by omega) (by omega)
    refine ⟨k+1,p,?_⟩
    have := s_eq v
    rw [Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    omega

/-- Maximum left displacement at clock C-j. A run stops as soon as
    the checkpoint is recovered, so we only need updates on the left. -/
structure Guard (k : Nat) (f : Nat → Nat) : Prop where
  width : ∀ j < 4*k, f j ≤ 5^k
  inject : ∀ j < 4*k, 4*k ≤ f j + 2 + s j
  step : ∀ j, j+1 < 4*k → ∀ x < f (j+1), F x ≤ f j + s j
  after : ∀ x < f 0, 4*k ≤ F x →
    let y := F x - 4*k
    2 ≤ k ∧ y+1 < 5^k ∧ (4*k < F y + 2 → F y + 1 - 4*k < 5^k ∧ F (F y+1-4*k) + 6 ≤ 4*k)

theorem leftDigits {p k t : Nat} (ht : p*5^k ≤ t) (hc : t < (p+1)*5^k) :
    s t + s ((p+1)*5^k-1-t) = s p + 4*k := by
  have b := block p k ((p+1)*5^k-1-t) (by rw [Nat.succ_mul] at *; omega)
  rw [show (p+1)*5^k - 1 - ((p+1)*5^k-1-t) = t by omega] at b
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

set_option maxHeartbeats 600000 in
theorem carryEnd {k p : Nat} {f v : Nat → Nat} (hk : 1 ≤ k) (g : Guard k f)
    (hp : s (p+1) = s p+1) {l : Nat} (hs : Follows v l) (C : Nat) (hl : l ≤ C) (hc : C = (p+1)*5^k)
    (hb : C ≤ v C + f 0) :
    ∃ i, C ≤ i ∧ i ≤ C+4 ∧ i ≤ v i ∧ Safe v C i := by
  by_cases he : C ≤ v C
  · exact ⟨C, by omega, by omega, he,fun t ht hu => by omega⟩
  have ht : 4 < 5^k := by
    have h : 5^1 ≤ 5^k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hC : s C = s p + 1 := by simpa [← hc,hp,s_zero] using s_prefix (p+1) k 0 (by omega)
  have hC' : s (C+1) = s p+2 := by
    rw [hc,s_prefix _ _ _ (by omega),hp,small 1 (by decide)]
  have eq : C = p*5^k+5^k := by rw [hc,Nat.succ_mul]
  have w := g.width 0 (by omega)
  have d := leftDigits (p := p) (k := k) (t := v C) (by omega) (by omega)
  rw [← hc] at d
  let x := C-1-v C
  have E : F (v C)+1+F x = C+s p+4*k := by unfold F x; omega
  have B : s C ≤ F (v C)+1 := by
    have := s_le_self p
    have hm := Nat.le_mul_of_pos_right p (by omega : 0 < 5^k)
    unfold F
    omega
  have A : v (C+1) + F x = C+4*k-1 := by rw [hs C hl]; omega
  by_cases h1 : C+1 ≤ v (C+1)
  · exact ⟨C+1,by omega,by omega,h1,prepend B (fun i h h' => by omega)⟩
  have par := parity x
  obtain ⟨hk2,hy,hz⟩ := g.after x (by unfold x; omega) (by omega)
  let y := F x - 4*k
  have dy := leftDigits (p := p) (k := k) (t := v (C+1)) (by omega) (by omega)
  rw [← hc,show C-1-v (C+1) = y by unfold y; omega] at dy
  have D : v (C+1)< C ∧ C-1-v (C+1)=y := by unfold y; omega
  have C2 : s (C+2)=s p+3 := by rw [hc,s_prefix _ _ _ (by omega),hp,small 2 (by decide)]
  have C3 : s (C+3)=s p+4 := by rw [hc,s_prefix _ _ _ (by omega),hp,small 3 (by decide)]
  have t := Nat.le_mul_of_pos_right p (by omega : 0 < 5^k)
  have safe : s (C+1) ≤ F (v (C+1))+1 := by
    have m := s_le_self p
    change y+1 < 5^k at hy
    unfold F
    omega
  have h2 : v (C+2)+F y = C+4*k-2 := by
    rw [hs (C+1) (by omega)]
    unfold F at *
    omega
  by_cases good : C+2 ≤ v (C+2)
  · exact ⟨C+2,by omega,by omega,good,prepend B (prepend safe (fun i h h' => by omega))⟩
  have ev := parity y
  by_cases h0 : v (C+2) = C
  · have v3 : v (C+3) = C-1 := by
      rw [hs (C+2) (by omega),h0]
      unfold F; omega
    have q := leftDigits (p := p) (k := k) (t := C-1) (by omega) (by omega)
    rw [← hc,Nat.sub_self,s_zero] at q
    have z : C+4+s (C+3) ≤ F (v (C+3))+1 := by rw [v3]; unfold F; omega
    have w : s (C+2) ≤ F (v (C+2))+1 := by unfold F; rw [h0]; omega
    refine ⟨C+4,by omega,by omega,?_,prepend B (prepend safe (prepend w (prepend
      (by change s (C+3) ≤ F (v (C+3))+1; omega) (fun i h h' => by omega))))⟩
    rw [hs (C+3) (by omega)]
    omega
  change 4*k < F y+2 → _ at hz
  obtain ⟨hw,hw'⟩ := hz (by omega)
  change F y+1-4*k<5^k at hw
  change F (F y+1-4*k)+6 ≤ 4*k at hw'
  have dw := leftDigits (p := p) (k := k) (t := v (C+2)) (by omega) (by omega)
  rw [← hc,show C-1-v (C+2)=F y+1-4*k by omega] at dw
  have z : C+3+s (C+2) ≤ F (v (C+2))+1 := by
    unfold F at *
    omega
  refine ⟨C+3,by omega,by omega,?_,prepend B (prepend safe (prepend
    (by change s (C+2) ≤ F (v (C+2))+1; omega) (fun i h h' => by omega)))⟩
  rw [hs (C+2) (by omega)]
  omega

end Quinary
