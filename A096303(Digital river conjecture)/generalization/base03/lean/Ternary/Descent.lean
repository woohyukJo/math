import Ternary.Bounds
namespace Ternary

def offset (k : Nat) := 2*3^(k-1)
def center (k : Nat) : Int := (2*3^k : Nat)

theorem exactRun (K e k : Nat) (hk : 12 ≤ k) (n : Nat) (hn : n ≤ 3^(k-1))
    (z : Int) (i : Nat) (hi : i+n ≤ 3^(k/2))
    (hl : -(radius k i : Int) ≤ z) (hu : z ≤ radius k i) :
    run K e (offset k) n (center k + z) =
      center k + run (2*k-1) 0 0 n z := by
  induction n generalizing z i with
  | zero => rfl
  | succ n ih =>
    have h := radius_lt (i := i) hk (by omega)
    have next := advance (K := 2*k-1) (e := 0) (n := n) hk (by omega) (by decide) (by omega) hl hu
    rw [run, run]
    unfold center offset
    rw [exactStep _ _ _ _ (by omega) hn z (by omega) (by omega), Nat.zero_add]
    exact ih (by omega) _ (i+1) (by omega) next.1 next.2

/-- Entry and window bounds needed for one inductive step, §§5–6. -/
def Prepared (K e k : Nat) :=
  ∃ m, U K = offset k + U (2*k-1) + m ∧
    ∀ y, Within K y → ∃ z, Within (2*k-1) z ∧
      run K e (offset k + U (2*k-1)) m y = center k + z

theorem descent (K e k : Nat) (hk : 12 ≤ k) (prep : Prepared K e k)
    (ih : Collapse (2*k-1) 0) : Collapse K e := by
  obtain ⟨m,hm,prep⟩ := prep
  obtain ⟨v,hv⟩ := ih
  have hn : U (2*k-1) ≤ 3^(k-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨run K e 0 (offset k) (center k + v), ?_⟩
  intro y hy
  obtain ⟨z,hz,he⟩ := prep y hy
  obtain ⟨hn',hl,hu⟩ := beginRun (k := k) (by omega) hz
  rw [hm, splitRun, Nat.zero_add, he, splitRun, Nat.zero_add,
      exactRun K e k hk _ hn z 0 (by omega) hl hu, hv z hz]

/-- k₀=1094, kᵣ₊₁=Pᵣ. The odd parameter Dᵣ is 2kᵣ−1. -/
def scale : Nat → Nat
  | 0 => 1094
  | r+1 => 3^(scale r)

theorem grows (n : Nat) : n < 3^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem scaleLower (r : Nat) : 1094+r ≤ scale r := by
  induction r with
  | zero => decide
  | succ r ih => rw [scale]; have := grows (scale r); omega

def Preparation := ∀ r,
  Prepared (2*scale (r+1)-1) 0 (scale r) ∧ Prepared (2*scale (r+1)) 1 (scale r)

theorem signedInduction (base : Collapse 2187 0) (prep : Preparation) (r : Nat) :
    Collapse (2*scale r-1) 0 ∧ Collapse (2*scale (r+1)) 1 := by
  have odd (j : Nat) : Collapse (2*scale j-1) 0 := by
    induction j with
    | zero => exact base
    | succ j ih =>
      have := scaleLower j
      exact descent _ _ _ (by omega) (prep j).1 ih
  have := scaleLower r
  exact ⟨odd r, descent _ _ _ (by omega) (prep r).2 (odd r)⟩

end Ternary
