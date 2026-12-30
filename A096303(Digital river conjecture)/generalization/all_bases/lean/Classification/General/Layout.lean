import Classification.General.Increasing

/-! Separation of the three variable digit fields in the decreasing rows.
The field widths are chosen after all the bounded low digits are known. -/
namespace Classification.General

variable {b : Nat}

theorem affine_pow (hb : 2 ≤ b) (a c : Nat) :
    ∃ t, ∀ n ≥ t, a*n+c < b^n := by
  let k := 2*a+c
  refine ⟨k+k, ?_⟩
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  have hj : k ≤ j := by omega
  have h := Nat.mul_le_mul (pow_grows hb k) (pow_grows hb j)
  have hk := Nat.mul_le_mul_left a hj
  rw [Nat.pow_add]
  rw [Nat.succ_mul, Nat.mul_succ] at h
  have id : k*j = 2*(a*j)+c*j := by
    unfold k
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [id] at h
  rw [Nat.mul_add a k j]
  unfold k at *
  omega

theorem fin_bound {N : Nat} (x : Fin N → Nat) :
    ∃ L, ∀ i, x i ≤ L := by
  have aux (j : Nat) (l : List Nat) : j ∈ l → j ≤ l.sum := by
    induction l with
    | nil => simp
    | cons k l ih =>
      simp only [List.mem_cons, List.sum_cons]
      rintro (rfl | h)
      · omega
      have := ih h
      omega
  exact ⟨(List.ofFn x).sum, fun i =>
    aux _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩

/-- Padded row and baseline, with uniform separation for all the carries. -/
structure Layout (b n K L C v W : Nat) : Prop where
  positive : 0 < W
  multiple : b-1 ∣ W
  baseline : b-1 ∣ v
  low : L ≤ W
  mid : v ≤ W
  room : ∀ r, W ≤ (b-1)*r → (K+n+3)*W < b^r
  sums : ∀ i j t x : Nat, 0 < i → i ≤ (t+1)*K → j ≤ (n+1)*n → t ≤ n →
    b^t ≤ max 1 n → x ≤ L →
    digits b (i*W + j*v + t*C + x) = v + digits b (j*(b-1)) +
      digits b (t*(b-1)) + digits b x

theorem Layout.assigned {n K L C v W : Nat} (h : Layout b n K L C v W)
    (i j x : Nat) (hi : 0 < i) (hi' : i ≤ K) (hj : j ≤ n) (hx : x ≤ L) :
    step b 0 (i*W+j*v+x) =
      i*W+(j+1)*v+(step b 0 x + digits b (j*(b-1))) := by
  have both (w : Nat) : w ≤ (n+1)*w :=
    Nat.le_mul_of_pos_left w (Nat.succ_pos n)
  have e := h.sums i j 0 x hi (by simpa using hi')
    (Nat.le_trans hj (both n)) (Nat.zero_le _) (by rw [Nat.pow_zero]; omega) hx
  simp only [Nat.zero_mul, Nat.add_zero, digits_zero] at e
  rw [step, step, e, Nat.succ_mul]
  omega

/-- Choose p only after the low field, and l only after the multiplier Z.
The lower cutoff on l may be shared by all positive multipliers Z. -/
theorem layout_ready (hb : 2 ≤ b) {n K L c : Nat} (hc : L < b^c) :
    ∃ p0, ∀ p ≥ p0, ∃ l0, ∀ l ≥ l0, ∀ Z : Nat, 0 < Z → b-1 ∣ Z →
      (∀ i t, 0 < i → i ≤ (t+1)*K → t ≤ n → b^t ≤ max 1 n →
        digits b (i*Z) = (b-1)*b^p) →
      Layout b n K L ((b-1)*b^c) ((b-1)*b^p) (Z*b^l) := by
  let D := b-1
  obtain ⟨r0, room⟩ := affine_pow hb ((K+n+3)*D) 0
  refine ⟨(n*D+1)*b^c, ?_⟩
  intro p hp
  refine ⟨((n+1)*n*D+1)*b^p + D*r0 + D*b^p + L, ?_⟩
  intro l hl Z Zpos Zd sums
  have hbig := pow_grows hb l
  have hz := Nat.le_mul_of_pos_left (b^l) Zpos
  have hwidth : ((n+1)*n*D+1)*b^p < b^l := by omega
  have hsmall : (n*D+1)*b^c < b^p := Nat.lt_of_le_of_lt hp (pow_grows hb p)
  refine ⟨by omega, Nat.dvd_mul_right_of_dvd Zd _, Nat.dvd_mul_right _ _, by omega,
    show D*b^p ≤ Z*b^l from by omega, ?_, ?_⟩
  · intro r h
    have rlarge : r0 ≤ r := by
      apply Nat.le_of_mul_le_mul_left (c := D) _ (by unfold D; omega)
      exact Nat.le_trans (show D*r0 ≤ Z*b^l by omega) h
    have g := Nat.mul_le_mul_left (K+n+3) h
    have goal := room r rlarge
    rw [Nat.mul_assoc, Nat.add_zero] at goal
    exact Nat.lt_of_le_of_lt g goal
  intro i j t x hi hi' hj ht ht' hx
  have t0 := Nat.mul_le_mul_right (b^c) (Nat.mul_le_mul_right D ht)
  have j0 := Nat.mul_le_mul_right (b^p) (Nat.mul_le_mul_right D hj)
  rw [Nat.succ_mul] at hsmall hwidth
  have step1 : t*D*b^c+x < b^p := by omega
  have step2 : j*D*b^p+(t*D*b^c+x) < b^l := by omega
  rw [← Nat.mul_assoc i Z, ← Nat.mul_assoc j, ← Nat.mul_assoc t,
    Nat.add_assoc _ _ x, Nat.add_assoc, digits_prefix hb _ _ _ step2, sums i t hi hi' ht ht',
    digits_prefix hb _ _ _ step1, digits_prefix hb _ _ _ (Nat.lt_of_le_of_lt hx hc)]
  simp only [D, Nat.add_assoc]

end Classification.General
