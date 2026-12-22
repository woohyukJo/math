import Ternary.Core

namespace Ternary

def F (x : Nat) := x + s x
def Meet (x y : Nat) := ∃ i j, iter F i x = iter F j y
def Statement := ∀ x, 1 ≤ x → Meet x 1

theorem parity (x : Nat) : F x % 2 = 0 := by
  unfold F
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · simp [h, s_zero]
    have := ih (x / 3) (by omega)
    rw [s_eq x]
    omega

/-- An orbit enters a bounded window after crossing N. -/
theorem entry {d N B x : Nat} (hp : 0 < d ∨ 0 < x) (hx : x ≤ N)
    (hb : ∀ i, i < N → s i + d ≤ B + 1) :
    ∃ y ≤ B, Reaches d x (N + y) := by
  by_cases h : x = N
  · subst x
    exact ⟨0, Nat.zero_le _, reaches_refl _ _⟩
  have hi : x < T d x := by
    unfold T
    rcases hp with h' | h'
    · omega
    have := s_pos x h'
    omega
  have step : Reaches d x (T d x) := ⟨1,rfl⟩
  by_cases hs : T d x ≤ N
  · obtain ⟨y, hy, hr⟩ := entry (x := T d x) (by omega) hs hb
    exact ⟨y, hy, reaches_trans step hr⟩
  have := hb x (by omega)
  refine ⟨T d x - N, ?_, ?_⟩
  · unfold T at *
    omega
  · rw [Nat.add_sub_of_le (by omega : N ≤ T d x)]
    exact step
termination_by N - x
decreasing_by omega

def ones : Nat → Nat
  | 0 => 0
  | d+1 => 3 * ones d + 1

theorem ones_spec (d : Nat) : s (ones d) = d ∧ ones d < 3^d ∧ d ≤ ones d := by
  induction d with
  | zero => simp [ones,s_zero]
  | succ d ih =>
    rw [ones, s_mul_three_add_one, Nat.pow_succ]
    omega

/-- One bounded coalescence certificate per arbitrarily wide suffix suffices. -/
def Certificates := ∀ n : Nat, ∃ d L J : Nat,
  0 < d ∧ n ≤ 3^L ∧ J < 3^L ∧
  ∀ x ≤ 2*(d+L), Reaches d x J

theorem removal (cert : Certificates) : Statement := by
  intro n hn
  obtain ⟨d,L,J,hd,hL,hJ,hc⟩ := cert n
  obtain ⟨e,b,p⟩ := ones_spec d
  let N := ones d * 3^L
  have hN : n ≤ N := Nat.le_trans hL (Nat.le_mul_of_pos_left _ (by omega))
  have both (x : Nat) (hx : 1 ≤ x) (hu : x ≤ N) : Reaches 0 x (N + J) := by
    have bound (i : Nat) (hi : i < N) : s i + 0 ≤ 2*(d+L)+1 := by
      have h : i < 3^(d+L) := by
        rw [Nat.pow_add]
        exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.le_of_lt b))
      have := s_le_of_lt_pow _ _ h
      omega
    obtain ⟨y,hy,hr⟩ := entry (Or.inr hx) hu bound
    have hc' : Reaches (0+s (ones d)) y J := by simpa [e] using hc y hy
    exact reaches_trans hr (reaches_prefix hc' hJ)
  obtain ⟨i,hi⟩ := both n hn hN
  obtain ⟨j,hj⟩ := both 1 (by decide) (Nat.le_trans hn hN)
  exact ⟨i,j,hi.trans hj.symm⟩

end Ternary
