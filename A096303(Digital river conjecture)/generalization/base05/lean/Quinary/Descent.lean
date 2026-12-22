import Quinary.Bounds
namespace Quinary

def offset (k : Nat) := 4*5^(k-1)
def center (k : Nat) : Int := (4*5^k : Nat)

theorem exactRun (K e k : Nat) (hk : 12 ≤ k) (n : Nat) (hn : n ≤ 5^(k-1))
    (z : Int) (i : Nat) (hi : i+n ≤ 5^(k/2))
    (hl : -(radius k i : Int) ≤ z) (hu : z ≤ radius k i) :
    run K e (offset k) n (center k + z) =
      center k + run (4*k-1) 0 0 n z := by
  induction n generalizing z i with
  | zero => rfl
  | succ n ih =>
    have h := radius_lt (i := i) hk (by omega)
    have next := advance (K := 4*k-1) (e := 0) (n := n) hk (by omega) (by decide) (by omega) hl hu
    rw [run, run]
    unfold center offset
    rw [exactStep _ _ _ _ (by omega) hn z (by omega) (by omega), Nat.zero_add]
    exact ih (by omega) _ (i+1) (by omega) next.1 next.2

/-- Entry and window bounds needed for one inductive step, §7. -/
def Prepared (K e k : Nat) :=
  ∃ m, U K = offset k + U (4*k-1) + m ∧
    ∀ y, Within K y → ∃ z, Within (4*k-1) z ∧
      run K e (offset k + U (4*k-1)) m y = center k + z

theorem descent (K e k : Nat) (hk : 12 ≤ k) (prep : Prepared K e k)
    (ih : Collapse (4*k-1) 0) : Collapse K e := by
  obtain ⟨m,hm,prep⟩ := prep
  obtain ⟨v,hv⟩ := ih
  have hn : U (4*k-1) ≤ 5^(k-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨run K e 0 (offset k) (center k + v), ?_⟩
  intro y hy
  obtain ⟨z,hz,he⟩ := prep y hy
  obtain ⟨hn',hl,hu⟩ := beginRun (k := k) (by omega) hz
  rw [hm, splitRun, Nat.zero_add, he, splitRun, Nat.zero_add,
      exactRun K e k hk _ hn z 0 (by omega) hl hu, hv z hz]

/-- k₀=750, kᵣ₊₁=Pᵣ. The odd parameter Lᵣ is 4kᵣ−1. -/
def scale : Nat → Nat
  | 0 => 750
  | r+1 => 5^(scale r)

theorem grows (n : Nat) : n < 5^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem scaleLower (r : Nat) : 750+r ≤ scale r := by
  induction r with
  | zero => decide
  | succ r ih => rw [scale]; have := grows (scale r); omega

def Preparation := ∀ r,
  Prepared (4*scale (r+1)-1) 0 (scale r) ∧ Prepared (4*scale (r+1)) 1 (scale r)

theorem signedInduction (base : Collapse 2999 0) (prep : Preparation) (r : Nat) :
    Collapse (4*scale r-1) 0 ∧ Collapse (4*scale (r+1)) 1 := by
  have odd (j : Nat) : Collapse (4*scale j-1) 0 := by
    induction j with
    | zero => exact base
    | succ j ih =>
      have := scaleLower j
      exact descent _ _ _ (by omega) (prep j).1 ih
  have := scaleLower r
  exact ⟨odd r, descent _ _ _ (by omega) (prep r).2 (odd r)⟩

end Quinary
