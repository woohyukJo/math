import Quaternary.Stride.Signed
namespace Quaternary.Stride

theorem advance {K e k i n : Nat} {z : Int} (hk : 12 ≤ k) (hK : K ≤ 3*k) (he : e ≤ 1)
    (hn : i+n+1 ≤ 4^(k/2)) (hl : -(radius k i : Int) ≤ z) (hu : z ≤ radius k i) :
    -(radius k (i+1) : Int) ≤ update K e n z ∧ update K e n z ≤ radius k (i+1) := by
  have h := radius_lt (i := i) hk (by omega)
  have hp : 4^(k/2) ≤ radius k i := Nat.le_add_right _ _
  have b := s_le_of_lt_pow k z.toNat (by omega)
  have c := s_le_of_lt_pow k (-1-z).toNat (by omega)
  have d := rhoSmall k n (by omega)
  have f := rhoSmall k (n+e) (by omega)
  have eq : radius k (i+1) = radius k i + 8*k := by
    unfold radius
    rw [Nat.succ_mul, Nat.add_assoc]
  rw [eq]
  unfold update
  split <;> omega

def offset (k : Nat) := 3*L k


theorem exactRun (K e k : Nat) (hk : 12 ≤ k) (n : Nat) (hn : n ≤ L k)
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

/-- Entry and window bounds needed for one inductive step, §6. -/
def Prepared (K e k : Nat) :=
  ∃ m, U K = offset k + U (3*k-1) + m ∧
    ∀ y, Within K y → Chi (U K) y → ∃ z, Within (3*k-1) z ∧ Chi (U (3*k-1)) z ∧
      run K e (offset k + U (3*k-1)) m y = center k + z

theorem descent (K e k : Nat) (hk : 12 ≤ k) (prep : Prepared K e k)
    (ih : Collapse (3*k-1) 0) : Collapse K e := by
  obtain ⟨m,hm,prep⟩ := prep
  obtain ⟨v,hv⟩ := ih
  have hn : U (3*k-1) ≤ L k :=
    by
      have a := Nat.pow_le_pow_right (by decide : 0<4) (by omega : (3*k-1)/6+1≤k)
      rw [Nat.pow_succ] at a
      unfold U L;omega
  refine ⟨run K e 0 (offset k) (center k + v), ?_⟩
  intro y hy cy
  obtain ⟨z,hz,cz,he⟩ := prep y hy cy
  obtain ⟨hn',hl,hu⟩ := beginRun (k := k) (by omega) hz
  have heq := hv z hz cz
  rw [hm, splitRun, Nat.zero_add, he, splitRun, Nat.zero_add,
      exactRun K e k hk _ hn z 0 (by omega) hl hu, heq]

def Preparation := ∀ r,
  Prepared (3*scale (r+1)-1) 0 (scale r) ∧ Prepared (3*scale (r+1)-2) 1 (scale r)

theorem signedInduction (base : Collapse 749 0) (prep : Preparation) (r : Nat) :
    Collapse (3*scale r-1) 0 ∧ Collapse (3*scale (r+1)-2) 1 := by
  have odd (j : Nat) : Collapse (3*scale j-1) 0 := by
    induction j with
    | zero => exact base
    | succ j ih =>
      have := scaleLower j
      exact descent _ _ _ (by omega) (prep j).1 ih
  have := scaleLower r
  exact ⟨odd r, descent _ _ _ (by omega) (prep r).2 (odd r)⟩

end Quaternary.Stride
