import Quaternary.Bounds
namespace Quaternary

def offset (k : Nat) := 3*4^(k-1)
def center (k : Nat) : Int := (3*4^k : Nat)

theorem exactRun (K e k : Nat) (hk : 12 ≤ k) (n : Nat) (hn : n ≤ 4^(k-1))
    (z : Int) (i : Nat) (hi : i+n ≤ 4^(k/2))
    (hl : -(radius k i : Int) ≤ z) (hu : z ≤ radius k i) :
    run K e (offset k) n (center k + z) =
      center k + run (3*k-1) 0 0 n z := by
  induction n generalizing z i with
  | zero => rfl
  | succ n ih =>
    have h := radius_lt (i := i) hk (by omega)
    have next := advance (K := 3*k-1) (e := 0) (n := n) hk (by omega) (by decide) (by omega) hl hu
    rw [run, run]
    unfold center offset
    rw [exactStep _ _ _ _ (by omega) hn z (by omega) (by omega), Nat.zero_add]
    exact ih (by omega) _ (i+1) (by omega) next.1 next.2

/-- Entry and window bounds needed for one inductive step, §7. -/
def Prepared (K e k : Nat) :=
  ∃ m, U K = offset k + U (3*k-1) + m ∧
    ∀ y, Within K y → ∃ z, Within (3*k-1) z ∧
      run K e (offset k + U (3*k-1)) m y = center k + z

theorem descent (K e k : Nat) (hk : 12 ≤ k) (prep : Prepared K e k)
    (ih : Collapse (3*k-1) 0) : Collapse K e := by
  obtain ⟨m,hm,prep⟩ := prep
  obtain ⟨v,hv⟩ := ih
  have hn : U (3*k-1) ≤ 4^(k-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨fun i => run K e 0 (offset k) (center k + v i), ?_⟩
  intro y hy
  obtain ⟨z,hz,he⟩ := prep y hy
  obtain ⟨hn',hl,hu⟩ := beginRun (k := k) (by omega) hz
  obtain ⟨i,hi,heq⟩ := hv z hz
  refine ⟨i,hi,?_⟩
  rw [hm, splitRun, Nat.zero_add, he, splitRun, Nat.zero_add,
      exactRun K e k hk _ hn z 0 (by omega) hl hu, heq]

/-- k₀=250, kᵣ₊₁=Pᵣ. The inductive parameter Lᵣ is 3kᵣ−1. -/
def scale : Nat → Nat
  | 0 => 250
  | r+1 => 4^(scale r)

theorem grows (n : Nat) : n < 4^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem scaleLower (r : Nat) : 250+r ≤ scale r := by
  induction r with
  | zero => decide
  | succ r ih => rw [scale]; have := grows (scale r); omega

def Preparation := ∀ r,
  Prepared (3*scale (r+1)-1) 0 (scale r) ∧ Prepared (3*scale (r+1)) 1 (scale r)

theorem signedInduction (base : Collapse 749 0) (prep : Preparation) (r : Nat) :
    Collapse (3*scale r-1) 0 ∧ Collapse (3*scale (r+1)) 1 := by
  have odd (j : Nat) : Collapse (3*scale j-1) 0 := by
    induction j with
    | zero => exact base
    | succ j ih =>
      have := scaleLower j
      exact descent _ _ _ (by omega) (prep j).1 ih
  have := scaleLower r
  exact ⟨odd r, descent _ _ _ (by omega) (prep r).2 (odd r)⟩

end Quaternary
