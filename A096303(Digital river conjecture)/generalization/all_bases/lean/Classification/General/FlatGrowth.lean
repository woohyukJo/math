import Classification.General.Focused
import Classification.General.GridContinuity
import Classification.General.ClockApprox

/-! A flat high-ratio time interval gives a quantitative lower bound
on growth inside its central spatial cell. Apply the negative coefficient
cutoff twice to approximate inverse times by sparse digit strings. -/
namespace Classification.General

open Mass CellPrice ExtremalCell CoarseExtremal AlignedPrice

private theorem flat_product {E P Q X Y K x y : Nat}
    (xp : 0 < X) (ep : 0 < E) (hp : 0 < P)
    (high : P*X ≤ Q*Y) (margin : 2*(K*Q) ≤ E)
    (lower : E*Y*x ≤ E*X*y+K*X*x) : x ≤ 2*Q*y := by
  have bound : E*X*x ≤ Q*(E*X*y)+Q*(K*X*x) := by
    rw [← Nat.mul_add]
    calc
      _ ≤ E*(P*X)*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.le_mul_of_pos_left _ hp))
      _ ≤ E*(Q*Y)*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ high)
      _ = Q*(E*Y*x) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ lower
  have pay : 2*(Q*(K*X*x)) ≤ E*X*x := by
    rw [show 2*(Q*(K*X*x)) = 2*(K*Q)*X*x by ac_rfl]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ margin)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ep xp)
  rw [show E*X*(2*Q*y) = 2*(Q*(E*X*y)) by ac_rfl]
  omega

theorem ExtremalCell.Flat.expansion {g : Grid} {E d s h i n K P Q : Nat}
    (f : Flat g E d s h) (p : Cell g s h) (bound : ChildBound g K)
    (hd : d ≤ h) (hn : n ≤ d) (high : High g P Q s h)
    (hp : 0 < P) (ep : 0 < E) (margin : 2*(K^n*Q) ≤ E) (hi : i < g.b^n) :
    X g s h ≤ (K^n*(2*Q))*Y g (cut g s h n i) (h-n) := by
  have child := bound.descend p (Nat.le_trans hn hd) hi
  have cmp := flat_product p.pos ep hp (Nat.le_of_lt high) margin (f.lower p bound hd hn hi)
  rw [Nat.mul_assoc (K^n)]
  exact Nat.le_trans child (Nat.mul_le_mul_left _ cmp)

/-- A small subinterval of a spatial cell has small relative mass,
uniformly over its starting position. -/
theorem short_inside {b : Nat} {z : Weight} (hb : 2 ≤ b) (hz : z.Valid) (M : Nat) :
    ∃ d, ∀ {H u k s t : Nat}, b^k ∣ u → u+b^k ≤ b^H → d ≤ k →
      u ≤ s → s ≤ t → t ≤ u+b^k → t-s ≤ b^(k-d) →
      M*(cumulative z b H t - cumulative z b H s) ≤ increment z b H u k := by
  obtain ⟨d,short⟩ := GridContinuity.forward hb hz M
  refine ⟨d,?_⟩
  intro H u k s t hdiv up deep low order high small
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le low
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : u ≤ t)
  have mass := short k deep i j (by omega) (by omega) (by omega)
  have isi := cumulative_prefix hb hz hdiv up (by omega : i ≤ b^k)
  have isj := cumulative_prefix hb hz hdiv up (by omega : j ≤ b^k)
  have below := cumulative_mono hz (by omega : 0 < b) (Nat.le_add_right u i)
    (by omega : u+i ≤ b^H)
  have difference := show cumulative z b H (u+j)-cumulative z b H (u+i) =
      levelMass z b (H-k) u*(cumulative z b k j - cumulative z b k i) by
    rw [Nat.mul_sub_left_distrib, ← isj, ← isi]
    omega
  rw [difference, Nat.mul_left_comm, increment, cumulative_prefix hb hz hdiv up (Nat.le_refl _),
    cumulative_top z (by omega)]
  exact Nat.mul_le_mul_left _ mass

end Classification.General
