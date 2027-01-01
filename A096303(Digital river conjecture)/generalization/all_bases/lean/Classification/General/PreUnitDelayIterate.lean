import Classification.General.PreUnitDelayLocal

/-!
The single-scale estimate can be iterated from a linear delay
U*(F+1). Here U absorbs the finitely many scales below onset.
-/
namespace Classification.General.PreUnitDelay

variable {b m w N : Nat} {a : Int} {allow : Int → Prop}

def Delayed (b : Nat) (a : Int) (allow : Int → Prop) (w U : Nat) : Prop :=
  ∀ {k F lo hi : Nat} {x : Nat → Nat} {p : Int},
    U*(F+1) ≤ lo → lo ≤ hi → hi ≤ b^(k+1) → x lo ≤ F →
    ExactPortion b a lo hi x → allow p → PortionPhase b a lo hi x p →
      x hi < w*b^k

theorem iterate (hb : 2 ≤ b) (fit : m+1 ≤ w) (src : ∀ k ≥ N, Step b m w a allow k) :
    Delayed b a allow (m+1) (b^(N+2)+b^2+1) := by
  intro k F lo hi x p late order stop init seg ok phase
  let U := b^(N+2)+b^2+1
  change U*(F+1) ≤ lo at late
  have start : b^(N+2) < lo := by
    have big := Nat.le_mul_of_pos_right U (show 0 < F+1 by omega)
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
    · exact Nat.lt_of_lt_of_le (ih order before seg phase)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)))
    by_cases inside : b^(k+1) ≤ lo
    · apply src k far inside order stop _ seg ok phase
      have big : b^2*F ≤ b^(k+2) :=
        Nat.le_trans (Nat.mul_le_mul (by unfold U; omega : b^2 ≤ U) (Nat.le_succ F))
          (Nat.le_trans late (Nat.le_trans order stop))
      rw [Nat.add_comm k 2,Nat.pow_add] at big
      have low : F ≤ b^k := Nat.le_of_mul_le_mul_left big (Nat.pow_pos (by omega))
      exact Nat.le_trans init (Nat.le_trans low (Nat.le_mul_of_pos_left _ (by omega)))
    have part := ih (by omega : lo ≤ b^(k+1)) (Nat.le_refl _)
      (seg.restrict (Nat.le_refl _) (by omega)) (phase.restrict (Nat.le_refl _) (by omega))
    have clock : lo ≤ b^(k+1) := by omega
    exact src k far (Nat.le_refl _) (by omega) stop
      (Nat.le_trans (Nat.le_of_lt part) (Nat.mul_le_mul_right _ fit))
      (seg.restrict clock (Nat.le_refl _)) ok (phase.restrict clock (Nat.le_refl _))

theorem Delayed.pace {U : Nat} (res : Delayed b a allow w U) : CutGap.Pace b a allow U 0 w := by
  intro p k F lo hi x late le stop init seg ok phase
  have sq : F+1 ≤ (F+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have bound := res (Nat.le_trans (Nat.mul_le_mul_left _ sq) late) le stop init seg ok phase
  exact Nat.le_trans (Nat.le_of_lt bound) (Nat.le_add_right _ _)

end Classification.General.PreUnitDelay
