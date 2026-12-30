import Classification.General.FiniteBridge
import Classification.General.Alignment

/-!
Terminal merging for a finite family on one odd doubling cycle.
The coefficient is signed and no conditions on the overshoots,
the target on the cycle or the residue of the height are imposed.
-/

namespace Classification.General

variable {b m α u M η q : Nat} {τ w : Fin M → Nat}

def entryPhase (m : Nat) (A : Int) (τ w : Nat) : Nat :=
  ((1 - A - ↑τ - ↑w) % ↑m).toNat

theorem entryPhase_eq (hm : 0 < m) (A : Int) (τ w : Nat) :
    ((entryPhase m A τ w : Int)+τ+w+A) % ↑m = (1 : Int) % ↑m := by
  unfold entryPhase
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.add_assoc, Int.add_assoc, Int.emod_add_emod]
  congr 1
  omega

/-- Common part N of the iteration count N+k. -/
def bridgeLength (b α M q ℓ : Nat) : Nat :=
  let K := ℓ+2
  let J := (q+1)*K+α+4*M+4
  b^(q+1)+2*J-K

/-- FiniteBridge (1), including the prescribed arithmetic progression,
least positive keys, the common target above Y and the external drift
of each preceding block. No restriction on distinctness is needed. -/
theorem finite_bridge (hb : 3 ≤ b) (e : Nat) (A : Int)
    (hD : b-1 = 2^α*m) (hm : m%2 = 1) (hu : 0 < u) (h0 : Nat)
    (hq : 4*M+4 ≤ b^q) (ht : ∀ i, 1 ≤ τ i ∧ τ i+4*M+4 ≤ b^q)
    (cycle : ∀ i, SameCycle m (entryPhase m A (τ i) (w i)) η) :
    ∃ (ℓ : Nat) (k : Fin M → Nat) (d0 : Nat),
      LeastKey m η η ℓ ∧ ℓ ≤ m ∧
      (∀ i, LeastKey m η (entryPhase m A (τ i) (w i)) (k i)) ∧
      (∀ i, k i ≤ ℓ) ∧ e < d0 ∧ ∀ H0 : Nat, ∃ h Y z : Nat,
        H0 < h ∧ h%u = h0%u ∧ b*b^(h+h) ≤ Y ∧
        BridgeBoundary b e d0 h Y A ∧ z < b^h ∧
        (∀ i, τ i < b^h ∧ w i < b^h) ∧ ∀ i,
          term b e (Y-τ i*b^h-1-w i) (bridgeLength b α M q ℓ + k i) = Y+z := by
  obtain ⟨ℓ, period, small, _, k, keys, bounds⟩ :=
    cycle_keys_period hm (fun i => entryPhase m A (τ i) (w i)) cycle
  let K := ℓ+2
  let J := (q+1)*K+α+4*M+4
  have hK : ∀ i, k i < K := fun i => Nat.lt_of_le_of_lt (bounds i) (by unfold K; omega)
  have hJ : K+α ≤ J := by unfold J; rw [Nat.succ_mul]; omega
  obtain ⟨d0, hd, done⟩ := bridge_with_keys hb e A hD hm hu h0 hq ht
    (fun i => entryPhase_eq (by omega : 0 < m) A (τ i) (w i)) keys hK
    (by unfold J; omega : 4*M ≤ J) hJ (by unfold J; omega)
  exact ⟨ℓ,k,d0,period,small,keys,bounds,hd,done⟩

end Classification.General
