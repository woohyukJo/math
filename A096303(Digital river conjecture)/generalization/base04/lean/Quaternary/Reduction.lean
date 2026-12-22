import Quaternary.Core

namespace Quaternary

def F (x : Nat) := x + s x
def Meet (x y : Nat) := ∃ i j, iter F i x = iter F j y
def ThreeCover := ∃ a b c : Nat, 0 < a ∧ 0 < b ∧ 0 < c ∧
    ∀ x, 0 < x → Meet x a ∨ Meet x b ∨ Meet x c

def TwoCover := ∃ a b : Nat, 0 < a ∧ 0 < b ∧
    ∀ x, 0 < x → Meet x a ∨ Meet x b

theorem digitMod (x : Nat) : s x % 3 = x % 3 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · simp [h, s_zero]
    have := ih (x / 4) (by omega)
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
  | d+1 => 4 * ones d + 1

theorem ones_spec (d : Nat) : s (ones d) = d ∧ ones d < 4^d ∧ d ≤ ones d := by
  induction d with
  | zero => simp [ones,s_zero]
  | succ d ih =>
    rw [ones, s_mul_four_add_one, Nat.pow_succ]
    omega

theorem stepMod (x : Nat) : F x % 3 = (2*x)%3 := by
  have := digitMod x
  unfold F
  omega

theorem zeroMod (i x : Nat) : iter F i x % 3 = 0 ↔ x%3=0 := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [iter,ih,stepMod];omega

theorem sameMod {x y : Nat} (h : Meet x y) : x%3=0 ↔ y%3=0 := by
  obtain ⟨i,j,e⟩ := h
  rw [← zeroMod i x,← zeroMod j y,e]

theorem lower : ¬ Meet 1 3 := by intro h; have := sameMod h;omega

end Quaternary
