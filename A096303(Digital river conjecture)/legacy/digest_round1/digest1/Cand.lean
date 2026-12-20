/-
  Digest 1 — Top-level assembly of the OEIS A096303 candidate proof.
  Imports `Embed` (which brings in `Core`, `Compare`, `Tables`, `Late`, `Diag`,
  `DiagChecks`, `Return`, `BaseLib`, `Base`, `Cap`, and `Descent`).
  Completely sorry-free: `DR.Cand.conjecture` depends only on the standard Lean axioms
  plus `Lean.ofReduceBool` for the verified finite checks (`native_decide`).
-/
import Embed

namespace DR
namespace Cand

/-! ## Proposition 7: descent induction `P₀(K_r)` and `P₁(K_{r+1})` -/

theorem descent_step_e (r e : Nat) (he : e ≤ 1) (hP : Pe 0 (Ktow r)) : Pe e (Ktow (r + 1)) := by
  obtain ⟨d, hd, hD⟩ := Ktow_pow r
  obtain ⟨hsize, h20⟩ := window_size d hd
  have hK : Ktow (r + 1) = 2 ^ (Ktow r + 1) := Ktow_succ r
  have hhalf : Ktow (r + 1) / 2 = 2 ^ Ktow r := by
    rw [hK, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  have hsmall : 2 ^ (Ktow r / 2) ≤ 2 ^ Ktow r := pow2_mono (by omega)
  have hU : 2 ^ Ktow r + 2 ^ (Ktow r / 2) ≤ 2 ^ (2 ^ Ktow r) := by
    have h2 : 2 ^ (Ktow r + 1) ≤ 2 ^ (2 ^ Ktow r) := pow2_mono (lt_two_pow' (Ktow r))
    rw [Nat.pow_succ] at h2; omega
  have key : ∀ y : Int,
      -(((8 * Ktow (r + 1)) ^ 10 : Nat) : Int) ≤ y → y ≤ ((20 * Ktow (r + 1) : Nat) : Int) →
      ∃ z : Int, -(((8 * Ktow r) ^ 10 : Nat) : Int) ≤ z ∧ z ≤ ((20 * Ktow r : Nat) : Int) ∧
        signedRun (Ktow (r + 1)) e (2 ^ (Ktow (r + 1) / 2)) y =
          signedSeg (Ktow (r + 1)) e 0 (2 ^ Ktow r)
            (((Ktow (r + 1) : Nat) : Int) + signedRun (Ktow r) 0 (2 ^ (Ktow r / 2)) z) := by
    intro y hy1 hy2
    obtain ⟨z, hz, hz1, hz2⟩ := signed_window r e he y hy1 hy2
    refine ⟨z, hz1, hz2, ?_⟩
    have hsplit : 2 ^ (Ktow (r + 1) / 2) = 2 ^ Ktow r + (2 ^ (Ktow r / 2) +
        (2 ^ (Ktow (r + 1) / 2) - (2 ^ Ktow r + 2 ^ (Ktow r / 2)))) := by rw [hhalf]; omega
    rw [signedRun_eq_seg, hsplit, signedSeg_split, signedSeg_split, Nat.zero_add, hz,
        signedRun_eq_seg (Ktow r) 0]
    congr 1; rw [hK]; rw [hD] at hz1 hz2 hsmall ⊢
    exact signedSeg_conj (2 ^ d) e (2 ^ (2 ^ d / 2)) ((8 * 2 ^ d) ^ 10) z hsmall hsize hz1 (by omega)
  intro y₁ y₂ h11 h12 h21 h22
  obtain ⟨z₁, a1, b1, e1⟩ := key y₁ h11 h12
  obtain ⟨z₂, a2, b2, e2⟩ := key y₂ h21 h22
  rw [e1, e2, hP z₁ z₂ a1 b1 a2 b2]

theorem descent_step (r : Nat) (h : Pe 0 (Ktow r)) :
    Pe 0 (Ktow (r + 1)) ∧ Pe 1 (Ktow (r + 1)) :=
  ⟨descent_step_e r 0 (by decide) h, descent_step_e r 1 (by decide) h⟩

theorem descent (r : Nat) : Pe 0 (Ktow r) := by
  induction r with
  | zero => exact descent_base
  | succ r ih => exact (descent_step r ih).1

theorem descent_one (r : Nat) : Pe 1 (Ktow (r + 1)) :=
  (descent_step r (descent r)).2

/-! ## Theorem 1: coalescence of all positive orbits -/

theorem common_point (q : Nat) : ∃ p, ∀ x, 1 ≤ x → x ≤ NN q → OnRiver x p := by
  obtain ⟨p, hp⟩ := third_interval q (by rw [hh_eq]; exact descent_one q)
  refine ⟨p, fun x hx hxN => ?_⟩
  obtain ⟨y, hy, hxy⟩ := two_intervals q x hx hxN
  exact onRiver_trans hxy (hp y hy)

theorem le_NN (q : Nat) : q ≤ NN q := by
  have h1 : q + 1 ≤ hh q := by rw [hh_eq]; exact le_Ktow (q + 1)
  have h2 : hh q < AA q := lt_two_pow' (hh q)
  have h3 : AA q ≤ AA q ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have h4 : AA q ^ 2 ≤ NN q := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem conjecture_of_commonPoints
    (h : ∀ n0, ∃ N p, n0 ≤ N ∧ ∀ x, 1 ≤ x → x ≤ N → OnRiver x p) : ConjectureA := by
  intro n hn; obtain ⟨N, p, hN, hall⟩ := h n
  exact ⟨p, hall n hn hN, hall 1 (Nat.le_refl 1) (by omega)⟩

/-- **Theorem 1** of `A096303_candidate.tex` — zero `sorry`s. -/
theorem conjecture : ConjectureA :=
  conjecture_of_commonPoints fun n0 => by
    obtain ⟨p, hp⟩ := common_point n0; exact ⟨NN n0, p, le_NN n0, hp⟩

end Cand
end DR
