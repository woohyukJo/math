import Init

/-!
A counting lemma for a translated integer coordinate z. The charge
q accounts for upward jumps beyond one. Ignore all coordinates in a
finite list and count how many other positions have been passed.
A step starting in that list earns no unit of progress, even if a
large downward jump has occurred earlier.
-/
namespace Classification.General.PreNearby

def free (xs : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => free xs n + if n ∈ xs then 0 else 1

variable {xs : List Nat} {u v x n : Nat}

theorem add_point (xs : List Nat) (x n : Nat) :
    free xs n ≤ free (x::xs) n + if x < n then 1 else 0 := by
  induction n with
  | zero => simp [free]
  | succ n ih =>
    rw [free,free]
    by_cases eq : n=x
    · subst n
      simp only [Nat.lt_irrefl,if_false,Nat.add_zero] at ih
      simp only [List.mem_cons,true_or,if_true,Nat.lt_succ_self]
      split <;> omega
    simp only [List.mem_cons,eq,false_or]
    split at ih <;> split <;> split <;> omega

theorem free_low (xs : List Nat) (n : Nat) : n ≤ free xs n + xs.length := by
  induction xs with
  | nil =>
    induction n with
    | zero => omega
    | succ n ih =>
      rw [free,if_neg (by simp)]
      omega
  | cons x xs ih =>
    have := add_point xs x n
    rw [List.length_cons]
    split at this <;> omega

theorem free_step (xs : List Nat) (u : Nat) :
    free xs u ≤ free xs (u+1) ∧ free xs (u+1) ≤ free xs u+1 := by
  rw [free]
  split <;> omega

theorem free_mono (xs : List Nat) (le : u ≤ v) :
    free xs u ≤ free xs v ∧ free xs v+u ≤ free xs u+v := by
  obtain ⟨j,rfl⟩ := Nat.le.dest le
  clear le
  induction j with
  | zero => simp
  | succ j ih =>
    have := free_step xs (u+j)
    rw [← Nat.add_assoc]
    omega

theorem free_high (xs : List Nat) (n : Nat) : free xs n ≤ n := by
  have := (free_mono xs (Nat.zero_le n)).2
  rw [free] at this
  omega

theorem paid {j k : Nat} (xs : List Nat) (le : j ≤ k) (move : v+j ≤ u+1+k) :
    free xs v+j ≤ free xs u+1+k ∧
    (u ∈ xs → free xs v+j ≤ free xs u+k) := by
  by_cases down : v ≤ u
  · have := (free_mono xs down).1
    omega
  have := (free_mono xs (by omega : u+1 ≤ v)).2
  rw [free] at this
  by_cases hit : u ∈ xs
  · rw [if_pos hit] at this
    omega
  rw [if_neg hit] at this
  exact ⟨by omega,fun yes => False.elim (hit yes)⟩

theorem count (z q : Nat → Nat) (xs : List Nat) (A T : Nat)
    (move : ∀ t, q t ≤ q (t+1) ∧ z (t+1)+q t ≤ z t+1+q (t+1)) :
    ∃ ys : List Nat,
      ys.length+z (A+T)+q A ≤ T+z A+q (A+T)+xs.length ∧
      ∀ t, A ≤ t → t < A+T → z t ∈ xs → t ∈ ys := by
  have walk (n : Nat) : ∃ ys : List Nat,
      ys.length+free xs (z (A+n))+q A ≤ n+free xs (z A)+q (A+n) ∧
      ∀ t, A ≤ t → t < A+n → z t ∈ xs → t ∈ ys := by
    induction n with
    | zero => exact ⟨[],by simp,by intros; omega⟩
    | succ n ih =>
      obtain ⟨ys,size,cover⟩ := ih
      have step := paid xs (move (A+n)).1 (move (A+n)).2
      rw [← Nat.add_assoc]
      by_cases hit : z (A+n) ∈ xs
      · have := step.2 hit
        refine ⟨(A+n)::ys,by rw [List.length_cons]; omega,?_⟩
        intro t l u mem
        by_cases eq : t=A+n
        · exact List.mem_cons.mpr (.inl eq)
        exact List.mem_cons.mpr (.inr (cover t l (by omega) mem))
      refine ⟨ys,by omega,?_⟩
      intro t l u mem
      by_cases eq : t=A+n
      · rw [eq] at mem
        contradiction
      exact cover t l (by omega) mem
  obtain ⟨ys,size,cover⟩ := walk T
  have := free_low xs (z (A+T))
  have := free_high xs (z A)
  exact ⟨ys,by omega,cover⟩

end Classification.General.PreNearby
