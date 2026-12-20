import ZeroCycle.Short.Guards
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem separate (m d i v : Nat) (hd : d≤D) (hlt : i<v) (hv : v<d*b^m) :
    ∃ k p : Nat, p*b^k ≤ i ∧ i < (p+1)*b^k ∧ (p+1)*b^k ≤ v ∧
      (p+1)*b^k+b^k ≤ d*b^m ∧ R.s (p+1) = R.s p+1 ∧ R.s p+1 ≤ R.s v := by
  have g := R.base
  induction m generalizing i v with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at hv
    refine ⟨0,i,?_⟩
    simp only [Nat.pow_zero,Nat.mul_one,R.small (i+1) (by omega),R.small i (by omega),R.small v (by omega)]
    simp;omega
  | succ m ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at hv ⊢
    have l := Nat.div_add_mod i b
    have u := Nat.div_add_mod v b
    have r := Nat.mod_lt v R.pos
    by_cases h : i/b=v/b
    · refine ⟨0,i,?_⟩
      have a := R.s_div i
      have h' := R.s_div v
      have c := R.digit (i/b) (i%b+1) (by rw [h] at l;omega)
      rw [show b*(i/b)+(i%b+1)=i+1 by omega] at c
      rw [h] at l a c
      simp only [Nat.pow_zero,Nat.mul_one]
      omega
    have klt : i/b≤v/b := (Nat.le_div_iff_mul_le R.pos).mpr (by rw [Nat.mul_comm];omega)
    obtain ⟨k,p,lo,hi,e,t,hp,hs⟩ := ih (i/b) (v/b) (by omega)
      ((Nat.div_lt_iff_lt_mul R.pos).mpr hv)
    have l' := (Nat.le_div_iff_mul_le R.pos).mp lo
    have h' := (Nat.div_lt_iff_lt_mul R.pos).mp hi
    have e' := (Nat.le_div_iff_mul_le R.pos).mp e
    have t' := Nat.mul_le_mul_right b t
    rw [Nat.add_mul] at t'
    refine ⟨k+1,p,?_,?_,?_,?_,hp,by rw [R.s_div v];omega⟩
    · rw [Nat.pow_succ,← Nat.mul_assoc];exact l'
    · rw [Nat.pow_succ,← Nat.mul_assoc];exact h'
    · rw [Nat.pow_succ,← Nat.mul_assoc];exact e'
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact t'

theorem leftDigits {p k t : Nat} (ht : p*b^k≤t) (hc : t<(p+1)*b^k) :
    R.s t + R.s ((p+1)*b^k-1-t) = R.s p+D*k := by
  rw [Nat.succ_mul] at hc ⊢
  have e := R.prefixSum p k (t-p*b^k) (by omega)
  rw [show p*b^k+(t-p*b^k)=t by omega] at e
  have c := R.complement k (t-p*b^k) (by omega)
  rw [show b^k-1-(t-p*b^k)=p*b^k+b^k-1-t by omega] at c
  omega

def Follows (v : Nat → Nat) (l : Nat) :=
  ∀ i, l≤i → v (i+1)=R.F (v i)+1-R.s i
def Safe (v : Nat → Nat) (l n : Nat) :=
  ∀ i, l≤i → i<n → R.s i ≤ R.F (v i)+1

theorem nextAligned {v : Nat → Nat} {l i : Nat} (h : R.Follows v l) (hl : l≤i)
    (al : R.EqD (v i) i) (ok : R.s i≤R.F (v i)+1) : R.EqD (v (i+1)) (i+1:Nat) := by
  have g := h i hl
  obtain ⟨m,e⟩ := al
  obtain ⟨q,t⟩ := R.sDiff i
  obtain ⟨r,u⟩ := R.sDiff (v i)
  unfold F at *
  exact ⟨m+m+r-q,by rw [Int.mul_sub,Int.mul_add,Int.mul_add];omega⟩

theorem along {v : Nat → Nat} {l t i : Nat} (h : R.Follows v l) (hl : l≤t)
    (al : R.EqD (v t) t) (hi : t≤i) (safe : R.Safe v t i) : R.EqD (v i) i := by
  induction hi with
  | refl => exact al
  | @step j hj ih =>
    change t≤j at hj
    exact R.nextAligned h (by omega) (ih (fun s a u => safe s a (by omega))) (safe _ hj (by omega))

theorem prepend {v : Nat → Nat} {t i : Nat} (h : R.s t≤R.F (v t)+1) (q : R.Safe v (t+1) i) :
    R.Safe v t i := by
  intro j l u
  by_cases e : j=t
  · exact e.symm ▸ h
  exact q j (by omega) u

end ZeroCycle.Short.Radix
