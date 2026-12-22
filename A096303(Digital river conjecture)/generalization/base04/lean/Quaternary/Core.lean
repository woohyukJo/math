/- Quaternary adaptation of the digit and orbit lemmas from DRCore. -/
namespace Quaternary
def s (n : Nat) : Nat :=
  if h : n = 0 then 0 else n % 4 + s (n / 4)
decreasing_by omega

theorem s_zero : s 0 = 0 := by rw [s]; simp

theorem s_digit (y b : Nat) (hb : b < 4) : s (4 * y + b) = s y + b := by
  by_cases h : 4 * y + b = 0
  · have hy : y = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hy; subst hb0; simp [s_zero]
  · rw [s]; simp only [h, dite_false]
    have h1 : (4 * y + b) % 4 = b := by omega
    have h2 : (4 * y + b) / 4 = y := by omega
    rw [h1, h2]; omega

theorem s_mul_four (y : Nat) : s (4 * y) = s y := by
  have := s_digit y 0 (by omega); simpa using this

theorem s_mul_four_add_one (y : Nat) : s (4 * y + 1) = s y + 1 := s_digit y 1 (by omega)

/-- decomposition of any n -/
theorem s_eq (n : Nat) : s n = s (n / 4) + n % 4 := by
  have h := s_digit (n / 4) (n % 4) (Nat.mod_lt _ (by omega))
  have e : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  rw [e] at h; exact h

theorem s_pos (n : Nat) (h : 1 ≤ n) : 1 ≤ s n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [s_eq n]
    by_cases h2 : n % 4 ≠ 0
    · omega
    · have : 1 ≤ n / 4 := by omega
      have := ih (n / 4) (by omega) this
      omega

theorem s_le_of_lt_pow (m x : Nat) (hx : x < 4 ^ m) : s x ≤ 3 * m := by
  induction m generalizing x with
  | zero => have : x = 0 := by simp at hx; omega
            subst this; simp [s_zero]
  | succ m ih =>
    rw [s_eq x]
    have hp : 4 ^ (m+1) = 4 ^ m * 4 := by rw [Nat.pow_succ]
    have : x / 4 < 4 ^ m := by omega
    have := ih (x / 4) this
    omega

theorem s_le_self (x : Nat) : s x ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [s_eq x]
    by_cases h : x = 0
    · subst h; simp [s_zero]
    · have := ih (x / 4) (by omega); omega

/-- prefix decomposition -/
theorem s_prefix (P m x : Nat) (hx : x < 4 ^ m) : s (P * 4 ^ m + x) = s P + s x := by
  induction m generalizing x with
  | zero => have : x = 0 := by simp at hx; omega
            subst this; simp [s_zero]
  | succ m ih =>
    have hp : 4 ^ (m+1) = 4 ^ m * 4 := by rw [Nat.pow_succ]
    have e : P * 4 ^ (m+1) + x = 4 * (P * 4 ^ m + x / 4) + x % 4 := by
      rw [hp, ← Nat.mul_assoc]
      have := Nat.div_add_mod x 4
      generalize P * 4 ^ m = a
      omega
    rw [e, s_digit _ _ (Nat.mod_lt _ (by omega)), ih (x / 4) (by omega), s_eq x]
    omega

/-- complement identity -/
theorem s_compl (t v : Nat) (hv : v < 4 ^ t) : s (4 ^ t - 1 - v) + s v = 3 * t := by
  induction t generalizing v with
  | zero => have : v = 0 := by simp at hv; omega
            subst this; simp [s_zero]
  | succ t ih =>
    have hp : 4 ^ (t+1) = 4 ^ t * 4 := by rw [Nat.pow_succ]

    have hy : v / 4 < 4 ^ t := by omega
    have e : 4 ^ (t+1) - 1 - v = 4 * (4 ^ t - 1 - v / 4) + (3 - v % 4) := by omega
    rw [e, s_digit _ _ (by omega), s_eq v]
    have := ih (v / 4) hy
    omega

def T (c n : Nat) : Nat := n + s n + c

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0,     x => x
  | k + 1, x => iter f k (f x)

theorem iter_add (f : Nat → Nat) (m n x : Nat) :
    iter f (m + n) x = iter f n (iter f m x) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n]
    simp only [iter]
    exact ih (f x)

theorem iter_succ' (f : Nat → Nat) (k x : Nat) : iter f (k + 1) x = f (iter f k x) := by
  have := iter_add f k 1 x; simpa [iter] using this

theorem iter_mono (c k x : Nat) : x ≤ iter (T c) k x := by
  induction k generalizing x with
  | zero => simp [iter]
  | succ k ih => simp only [iter]; have := ih (T c x); unfold T at *; omega

/-- x reaches v under T c -/
def Reaches (c x v : Nat) : Prop := ∃ k, iter (T c) k x = v

theorem reaches_refl (c x : Nat) : Reaches c x x := ⟨0, rfl⟩

theorem reaches_trans {c x y z : Nat} (h1 : Reaches c x y) (h2 : Reaches c y z) :
    Reaches c x z := by
  obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2
  exact ⟨i + j, by rw [iter_add, hi, hj]⟩

theorem T_prefix (c P m x : Nat) (hx : x < 4 ^ m) :
    T c (P * 4 ^ m + x) = P * 4 ^ m + T (c + s P) x := by
  unfold T; rw [s_prefix P m x hx]
  generalize P * 4 ^ m = A
  omega

theorem iter_prefix (c P m : Nat) : ∀ k u, iter (T (c + s P)) k u < 4 ^ m →
    iter (T c) k (P * 4 ^ m + u) = P * 4 ^ m + iter (T (c + s P)) k u := by
  intro k
  induction k with
  | zero => intro u _; simp [iter]
  | succ k ih =>
    intro u h
    simp only [iter] at h ⊢
    have hu : u < 4 ^ m := by
      have h1 := iter_mono (c + s P) k (T (c + s P) u)
      have h2 : u ≤ T (c + s P) u := by unfold T; omega
      omega
    rw [T_prefix c P m u hu]
    exact ih _ h

theorem reaches_prefix {c P m u J : Nat} (h : Reaches (c + s P) u J) (hJ : J < 4 ^ m) :
    Reaches c (P * 4 ^ m + u) (P * 4 ^ m + J) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [iter_prefix c P m k u (by rw [hk]; exact hJ), hk]⟩

end Quaternary
