import Quinary.Excess
namespace Quinary

/-- In the last quarter of the first word the prefix costs one.
    At the bottom scale the first 5^23 high costs remove all initial excess. -/
theorem sharpen {k K e T Q : Nat} (spec : Spec k Q)
    {P : Nat} (hp : P=5^k) (hK : K ≤ 4*P) (ht : 6*P ≤ T)
    {y : Nat → Int} (tr : Trace K e T y)
    (ub : ∀ i ≤ T, y i ≤ ((4*P:Nat):Int)+Q) :
    y (5*P) ≤ ((4*P:Nat):Int)+43*k := by
  rcases spec.cases with h|⟨h,q⟩
  · have := ub (5*P) (by omega)
    omega
  have p : 5^24 ≤ P := by rw [hp]; exact powMono (by omega)
  obtain ⟨f,hf⟩ := rev3
  have aux (n i : Nat) (eq : i+n=P) :
      y (5*P+i) ≤ ((4*P:Nat):Int)+((max (f i) (3125+(5^23-n)):Nat):Int) := by
    induction n generalizing i with
    | zero =>
      have := ub (5*P+i) (by omega)
      omega
    | succ n ih =>
      have a := hf i
      have u := hf (i+1)
      have b := ih (i+1) (by omega)
      rw [← Nat.add_assoc] at b
      rw [tr (5*P+i) (by omega)]
      apply posBound hp rfl hK (by have := ub (5*P+i+1) (by omega);omega) (by omega)
      intro z hz he
      have c := s_prefix 5 k i (by omega)
      rw [← hp,show s 5=1 from powSum 1] at c
      by_cases sm : z ≤ f (i+1)
      · have d := a.2.2 z sm
        omega
      have d := s_compl k i (by omega)
      rw [← hp] at d
      have r := s_le_of_lt_pow 23 (P-1-i) (by omega)
      have l := ub (5*P+i+1) (by omega)
      have g := s_le_of_lt_pow 24 z (by omega)
      unfold F
      omega
  have e' := aux P 0 (by omega)
  rw [Nat.add_zero] at e'
  have := hf 0
  omega

theorem lowTrace {k K e T : Nat} (hk : 750 ≤ k) (he : e ≤ 1)
    {P : Nat} (hp : P=5^k) (lo : 4*P-1 ≤ K)
    (hi : K ≤ 4*P) (ht : 9*P < T)
    {y : Nat → Int} (tr : Trace K e T y)
    (lb : ∀ i ≤ T, -((K/2:Nat):Int) ≤ y i)
    (t : Nat) (h : t ≤ 9*P) :
    -(4*(k:Int)+8) ≤ y t ∧ (s t = 1 → -1 ≤ y t) := by
  have big := linear k (by omega)
  have b := lb (t+1) (by omega)
  have c := s_le_of_lt_pow (k+2) t (by rw [Nat.pow_add];omega)
  have d := s_le_of_lt_pow (k+2) (t+e) (by rw [Nat.pow_add];omega)
  have r := s_le_of_lt_pow (k+1) (-1-y (t+1)).toNat (by rw [Nat.pow_succ];omega)
  have := linear k (by omega)
  rw [tr t (by omega)]
  unfold update
  split <;> omega

end Quinary
