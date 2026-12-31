import Classification.General.WideStep

/-!
Iteration over all powers, with no clock alignment assumed at entry.
An onset factor absorbs the finitely many powers below the threshold.
-/
namespace Classification.General.WidePrice

open Matched CutGap

variable {b k U F lo hi N K : Nat} {a p : Int} {x : Nat → Nat} {allow : Int → Prop}

def Delayed (b : Nat) (a : Int) (allow : Int → Prop) (U : Nat) : Prop :=
  ∀ {k F lo hi : Nat} {x : Nat → Nat} {p : Int},
    U*(F+1)^2 ≤ lo → lo ≤ hi → hi ≤ b^(k+1) → x lo ≤ F →
    ExactPortion b a lo hi x → allow p → PortionPhase b a lo hi x p → x hi < 2*b^k

theorem iterate (hb : 3 ≤ b) (src : ∀ k ≥ N, Step b a allow k) :
    Delayed b a allow (b^(N+2)+b^2+1) := by
  intro k F lo hi x p late le stop init seg ok phase
  let U := b^(N+2)+b^2+1
  change U*(F+1)^2 ≤ lo at late
  have start : b^(N+2) < lo := by
    have positive : 0 < (F+1)^2 := Nat.pow_pos (Nat.succ_pos _)
    have leU := Nat.le_mul_of_pos_right U positive
    unfold U at *
    omega
  induction k generalizing hi with
  | zero =>
    have := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 0+1 ≤ N+2)
    omega
  | succ k ih =>
    have far : N ≤ k := by
      apply Nat.le_of_not_gt
      intro near
      have := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : k+1+1 ≤ N+2)
      omega
    by_cases before : hi ≤ b^(k+1)
    · have := ih le before seg phase
      have := double_lt hb k
      omega
    by_cases inside : b^(k+1) ≤ lo
    · apply src k far seg ok phase inside le stop
      have big : b^2*F ≤ b^(k+2) := by
        have sq : F ≤ (F+1)^2 :=
          Nat.le_trans (Nat.le_succ _) (by
            rw [Nat.pow_two]
            exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        exact Nat.le_trans (Nat.mul_le_mul (by unfold U; omega : b^2 ≤ U) sq)
          (Nat.le_trans late (Nat.le_trans le stop))
      rw [Nat.pow_add,Nat.mul_comm (b^k)] at big
      have := Nat.le_of_mul_le_mul_left big (Nat.pow_pos (by omega : 0 < b))
      omega
    have part := ih (by omega : lo ≤ b^(k+1)) (Nat.le_refl _)
      (seg.restrict (Nat.le_refl _) (by omega)) (phase.restrict (Nat.le_refl _) (by omega))
    exact src k far (seg.restrict (by omega : lo ≤ b^(k+1)) (Nat.le_refl _)) ok
      (phase.restrict (by omega) (Nat.le_refl _)) (Nat.le_refl _) (by omega) stop
      (Nat.le_of_lt part)

theorem delayed (hb : 3 ≤ b) (rot : ∀ j, 8 ≤ j → Rotates (b^j) allow)
    (peak : LinearPeak b (a-1) K allow) (cap : a-1 ≤ ↑(b-1 : Nat))
    (tests : ∀ M, ∃ H, ∀ k ≥ H, Cuts b a allow M k) :
    ∃ U, Delayed b a allow U := by
  obtain ⟨N,next⟩ := steps hb rot peak cap tests
  exact ⟨_,iterate hb next⟩

end Classification.General.WidePrice
