import Main

/- Independent interface for the deposited preprint.
   No numerical hypothesis, external package, or imported auxiliary checker. -/
namespace BinaryAudit

def BinarySum (s : Nat → Nat) : Prop :=
  s 0 = 0 ∧ (∀ n, s (2*n) = s n) ∧ ∀ n, s (2*n+1) = s n + 1

def river (s : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => river s x i + s (river s x i)

open A096303

theorem law (x : Nat) : s2 x = x%2 + s2 (x/2) := by
  by_cases h : x = 0
  · subst x; simp
  · rw [s2, if_neg h]

theorem binary : BinarySum s2 := by
  refine ⟨by rw [s2]; simp, ?_, ?_⟩
  · intro n
    rw [law, show 2*n%2 = 0 by omega, show 2*n/2 = n by omega, Nat.zero_add]
  · intro n
    rw [law, show (2*n+1)%2 = 1 by omega, show (2*n+1)/2 = n by omega,
        Nat.add_comm]

theorem unique (s : Nat → Nat) (hs : BinarySum s) : s = s2 := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · subst x; exact hs.1.trans binary.1.symm
    have t := ih (x/2) (by omega)
    rcases (show x = 2*(x/2) ∨ x = 2*(x/2)+1 by omega) with a|a
    · conv => lhs; rw [a,hs.2.1,t]
      conv => rhs; rw [a,binary.2.1]
    · conv => lhs; rw [a,hs.2.2,t]
      conv => rhs; rw [a,binary.2.2]

theorem shift (s : Nat → Nat) (x i : Nat) :
    river s x (i+1) = river s (x+s x) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact congrArg (fun u : Nat => u + s u) ih

theorem terms (x i : Nat) : river s2 x i = Fpow i x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [shift, ih, Fpow, F]

theorem meeting (s : Nat → Nat) (hs : BinarySum s) (x : Nat) (hx : 0<x) :
    ∃ i j : Nat, river s x i = river s 1 j := by
  obtain ⟨i,j,h⟩ := statement x hx
  exact ⟨i,j,by rw [unique s hs,terms,terms,h]⟩

theorem tail (s : Nat → Nat) {x y i j : Nat} (h : river s x i = river s y j)
    (t : Nat) : river s x (i+t) = river s y (j+t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc]
    simp only [river, ih]

theorem commonTail (s : Nat → Nat) (hs : BinarySum s)
    (x y : Nat) (hx : 0<x) (hy : 0<y) :
    ∃ i j : Nat, ∀ t, river s x (i+t) = river s y (j+t) := by
  obtain ⟨i,u,a⟩ := meeting s hs x hx
  obtain ⟨j,v,b⟩ := meeting s hs y hy
  have eq := tail s a v
  rw [Nat.add_comm u v] at eq
  exact ⟨i+v,j+u,tail s (eq.trans (tail s b u).symm)⟩

theorem firstHit (s : Nat → Nat) (hs : BinarySum s) (x : Nat) (hx : 0<x) :
    ∃ i : Nat, (∃ j : Nat, river s x i = river s 1 j) ∧
      ∀ l : Nat, l<i → ∀ j : Nat, river s x l ≠ river s 1 j := by
  obtain ⟨n,h⟩ := meeting s hs x hx
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ex : ∃ l, l<n ∧ ∃ j, river s x l = river s 1 j
    · obtain ⟨l,lt,eq⟩ := ex
      exact ih l lt eq
    · exact ⟨n,h,fun l lt j eq => ex ⟨l,lt,j,eq⟩⟩

#print axioms binary
#print axioms unique
#print axioms meeting
#print axioms commonTail
#print axioms firstHit

end BinaryAudit
