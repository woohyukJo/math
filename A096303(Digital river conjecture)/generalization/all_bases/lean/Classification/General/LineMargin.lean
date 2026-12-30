import Classification.General.LineInterior

/-! Explicit sufficient bounds for extracting an interior interval.
At every desired relative precision b^(-k) it suffices to control the
record error and crossing floor to fixed smaller fractions of the
output width. The input/output ratio only needs a fixed upper bound. -/
namespace Classification.General.LinePortion

variable {b k p j d E F K R : Nat}

theorem Margin.powers (hb : 2 ≤ b) (inside : 2 < b^k) (kd : k ≤ d)
    (dp : d ≤ p) (kj : k ≤ j) (error : 2*b^d*E < b^j)
    (cost : K*(F+b^(p-d)) ≤ b^(j-k)) :
    Margin (b^p) (b^j) E (b^(p-k)) (b^(p-d)) (b^(j-k)) K F := by
  have pos : 0 < b := by omega
  refine ⟨?_, Nat.pow_le_pow_right pos (by omega), ?_, ?_, cost⟩
  · have h := Nat.mul_lt_mul_of_pos_left inside (Nat.pow_pos (n := p-k) pos)
    rw [Nat.pow_sub_mul_pow _ (by omega : k ≤ p)] at h
    omega
  · calc
      2*(b^p*E) = 2*b^d*E*b^(p-d) := by
        conv => lhs; rw [← Nat.pow_sub_mul_pow b dp]
        ac_rfl
      _ < b^j*b^(p-d) := Nat.mul_lt_mul_of_pos_right error (Nat.pow_pos pos)
  · rw [← Nat.pow_add, ← Nat.pow_add, show p+(j-k) = j+(p-k) by omega]
    exact Nat.le_refl _

/-- A fixed choice of finer time precision d works uniformly over the
two absolute widths. No common denominator in the two axes is assumed. -/
theorem Margin.choose (hb : 2 ≤ b) (inside : 2 < b^k) (K R : Nat) :
    ∃ d ≥ k, ∀ {p j E F : Nat}, d ≤ p → k ≤ j → b^p ≤ R*b^j →
      2*b^d*E < b^j → 2*K*b^k*F ≤ b^j →
      Margin (b^p) (b^j) E (b^(p-k)) (b^(p-d)) (b^(j-k)) K F := by
  let d := k+2*K*R
  have kd : k ≤ d := Nat.le_add_right _ _
  refine ⟨d, kd, ?_⟩
  intro p j E F dp kj ratio error floor
  apply Margin.powers hb inside kd dp kj error
  have pos : 0 < b := by omega
  have first : 2*K*F ≤ b^(j-k) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := k) pos)
    rwa [Nat.pow_sub_mul_pow _ kj, Nat.mul_right_comm]
  have second : 2*K*b^(p-d) ≤ b^(j-k) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := d) pos)
    have scale : 2*K*R ≤ b^(d-k) := by
      rw [show d-k = 2*K*R by unfold d; omega]
      exact Nat.le_of_lt (pow_grows hb _)
    calc
      2*K*b^(p-d)*b^d = 2*K*b^p := by rw [Nat.mul_assoc, Nat.pow_sub_mul_pow _ dp]
      _ ≤ 2*K*(R*b^j) := Nat.mul_le_mul_left _ ratio
      _ = 2*K*R*b^j := (Nat.mul_assoc _ _ _).symm
      _ ≤ b^(d-k)*b^j := Nat.mul_le_mul_right _ scale
      _ = b^(j-k)*b^d := by rw [← Nat.pow_add, ← Nat.pow_add, show d-k+j = j-k+d by omega]
  rw [Nat.mul_assoc] at first second
  rw [Nat.mul_add]
  omega

end Classification.General.LinePortion
