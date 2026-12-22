import Nonary.Period
namespace Nonary

/-- A strict checkpoint crosses a boundary C=(p+1)9^k.
    We only need a lower bound on s(v) on the right of the boundary. -/
theorem separate (m d : Nat) (hd : d ≤ 8) (i v : Nat) (hlt : i < v) (hv : v < d*9^m) :
    ∃ k p : Nat, p*9^k ≤ i ∧ i < (p+1)*9^k ∧ (p+1)*9^k ≤ v ∧
      (p+1)*9^k+9^k ≤ d*9^m ∧ s (p+1) = s p + 1 ∧ s p + 1 ≤ s v := by
  induction m generalizing i v with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at hv
    refine ⟨0,i,?_⟩
    simp only [Nat.pow_zero,Nat.mul_one,small (i+1) (by omega),small i (by omega),small v (by omega)]
    simp; omega
  | succ m ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at hv ⊢
    by_cases h : i/9 = v/9
    · refine ⟨0,i,?_⟩
      have a := s_eq i
      have b := s_eq v
      have c := s_eq (i+1)
      rw [show (i+1)/9=i/9 by omega] at c
      rw [← h] at b
      simp only [Nat.pow_zero,Nat.mul_one]
      omega
    obtain ⟨k,p,lo,hi,r,b,hp,hs⟩ := ih (i/9) (v/9) (by omega) (by omega)
    refine ⟨k+1,p,?_⟩
    have := s_eq v
    rw [Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    omega

/-- Maximum left displacement at clock C-j. A run stops as soon as
    the checkpoint is recovered, so we only need updates on the left. -/
structure Guard (k : Nat) (f : Nat → Nat) : Prop where
  width : ∀ j < 8*k, f j ≤ 9^k
  inject : ∀ j < 8*k, 8*k ≤ f j + 2 + s j
  step : ∀ j, j+1 < 8*k → ∀ x < f (j+1), F x ≤ f j + s j
  after : ∃ g : Nat → Nat, f 0 ≤ g 0 ∧ g 6 ≤ 1 ∧
    ∀ j < 6, g j+8 ≤ 9^k ∧ ∀ x < g j, F x+1+j ≤ 8*k+g (j+1)

theorem leftDigits {p k t : Nat} (ht : p*9^k ≤ t) (hc : t < (p+1)*9^k) :
    s t + s ((p+1)*9^k-1-t) = s p + 8*k := by
  have b := block p k ((p+1)*9^k-1-t) (by rw [Nat.succ_mul] at *; omega)
  rw [show (p+1)*9^k - 1 - ((p+1)*9^k-1-t) = t by omega] at b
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

def Aligned (i : Nat) (x : Int) := ∃ a : Int, x-i=8*a

theorem Aligned.mod {i : Nat} {x : Int} (h : Aligned i x) (p : 0 ≤ x) :
    x.toNat%8=i%8 := by
  obtain ⟨a,e⟩ := h
  have t := Int.add_mul_emod_self_left (i:Int) 8 a
  rw [show (i:Int)+8*a=x by omega] at t
  omega

theorem alignedNext {i : Nat} {v : Nat → Nat} {l : Nat}
    (hs : Follows v l) (hi : l ≤ i) (safe : s i ≤ F (v i)+1)
    (h : Aligned i (v i)) : Aligned (i+1) (v (i+1)) := by
  obtain ⟨a,e⟩ := h
  obtain ⟨p,hp⟩ := diff (v i)
  obtain ⟨q,hq⟩ := diff i
  refine ⟨2*a+p-q,?_⟩
  rw [hs i hi]
  unfold F at *
  omega

theorem carryEnd {k p : Nat} {f v : Nat → Nat} (hk : 2 ≤ k) (g : Guard k f)
    (hp : s (p+1)=s p+1) {l : Nat} (hs : Follows v l) (C : Nat) (hl : l ≤ C)
    (hc : C=(p+1)*9^k) (hb : C ≤ v C+f 0) (al : Aligned C (v C)) :
    ∃ i, C ≤ i ∧ i ≤ C+6 ∧ i ≤ v i ∧ Safe v C i := by
  obtain ⟨w,hw,b,step⟩ := g.after
  have len : 9^2 ≤ 9^k := Nat.pow_le_pow_right (by decide) hk
  have eq : C=p*9^k+9^k := by rw [hc,Nat.succ_mul]
  have aux (n j : Nat) (hj : j+n=6) (bound : C ≤ v (C+j)+w j)
      (e : Aligned (C+j) (v (C+j))) :
      ∃ i, C+j ≤ i ∧ i ≤ C+6 ∧ i ≤ v i ∧ Safe v (C+j) i := by
    induction n generalizing j with
    | zero =>
      rw [Nat.add_zero] at hj
      subst j
      obtain ⟨r,hr⟩ := e
      exact ⟨C+6,by omega,by omega,by omega,fun t l u => by omega⟩
    | succ n ih =>
      by_cases he : C+j ≤ v (C+j)
      · exact ⟨C+j,by omega,by omega,he,fun t l u => by omega⟩
      have left : v (C+j)<C := by obtain ⟨r,hr⟩ := e;omega
      have h := step j (by omega)
      have d := leftDigits (p := p) (k := k) (t := v (C+j)) (by omega) (by omega)
      rw [← hc] at d
      have a : s (C+j) = s p+1+j := by
        rw [hc,s_prefix _ _ _ (by omega),hp,small j (by omega)]
      have r := h.2 (C-1-v (C+j)) (by omega)
      have u : s (C+j) ≤ F (v (C+j))+1 := by
        have l1 := s_le_self p
        have t := Nat.mul_le_mul_left p (show 81 ≤ 9^k by omega)
        have t' := Nat.le_mul_of_pos_right p (by omega : 0<9^k)
        unfold F;omega
      have w' : C ≤ v (C+(j+1))+w (j+1) := by
        rw [← Nat.add_assoc,hs (C+j) (by omega)]
        unfold F at *
        omega
      obtain ⟨i,lo,hi,up,sf⟩ := ih (j+1) (by omega) w' (alignedNext (i := C+j) hs (by omega) u e)
      exact ⟨i,by omega,hi,up,prepend u sf⟩
  exact aux 6 0 rfl (by rw [Nat.add_zero];omega) al

end Nonary
