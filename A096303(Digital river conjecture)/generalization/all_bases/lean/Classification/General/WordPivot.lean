import Classification.General.WordCompare

/-! At a loss choose the leading digit where the clock and the
translated height differ. The pivot is the lower edge of the cell
containing the height. This choice puts the initial excess in a single
cell even if several boundaries were crossed. -/
namespace Classification.General.LowerWord

variable {b t z k h U : Nat}

private theorem last_diff (hb : 2 ≤ b) (deep : 4 ≤ h)
    (earlier : t/b^4 < z/b^4) (same : t/b^h = z/b^h) (le : t ≤ z) :
    ∃ k, 4 ≤ k ∧ k < h ∧ t/b^k < z/b^k ∧ t/b^(k+1) = z/b^(k+1) := by
  induction h with
  | zero => omega
  | succ h ih =>
    have pos : 0 < b^h := Nat.pow_pos (by omega)
    have order : t/b^h ≤ z/b^h :=
      (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) le)
    have ht : 4 ≤ h := by
      by_cases eq : h+1=4
      · rw [eq] at same; omega
      omega
    by_cases eq : t/b^h = z/b^h
    · obtain ⟨j,lo,hi,rest⟩ := ih ht eq
      exact ⟨j,lo,by omega,rest⟩
    exact ⟨h,ht,by omega,by omega,same⟩

theorem differ (hb : 2 ≤ b) (lt : t/b^k < z/b^k) (high : t/b^(k+1) = z/b^(k+1)) :
    ¬ b ∣ z/b^k ∧ digits b t + 1 ≤ digits b z + (b-1)*k := by
  have pos : 0 < b^k := Nat.pow_pos (by omega)
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at high
  have a := Nat.mod_add_div (t/b^k) b
  have c := Nat.mod_add_div (z/b^k) b
  rw [high] at a
  constructor
  · intro div
    rw [Nat.mod_eq_zero_of_dvd div] at c
    omega
  have left := digits_power_bound hb (Nat.mod_lt t pos)
  rw [TerminatingLimit.digits_split hb t k,TerminatingLimit.digits_split hb z k,
    digits_eq hb (t/b^k),digits_eq hb (z/b^k),high]
  omega

theorem pivot_exists (hb : 2 ≤ b) (deep : 4 ≤ h) (div : b^4 ∣ U)
    (low : U ≤ t) (lt : t < U+b^4) (above : U+b^4 ≤ z) (small : z < b^h) :
    ∃ k W, 4 ≤ k ∧ k < h ∧ b^k ∣ W ∧ ¬ b^(k+1) ∣ W ∧
      U+b^4 ≤ W ∧ W ≤ z ∧ z < W+b^k ∧ digits b t+1 ≤ digits b z+(b-1)*k := by
  have pos : 0 < b^4 := Nat.pow_pos (by omega)
  have diff : t/b^4 < z/b^4 := by
    obtain ⟨q,e⟩ := div
    rw [Nat.mul_comm] at e
    rw [e,← Nat.succ_mul] at lt above
    exact Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul pos).mpr lt)
      ((Nat.le_div_iff_mul_le pos).mpr above)
  have high : t/b^h=z/b^h := by rw [Nat.div_eq_of_lt (by omega : t<b^h),Nat.div_eq_of_lt small]
  obtain ⟨k,lo,hi,earlier,share⟩ := last_diff hb deep diff high (by omega)
  obtain ⟨exactOrder,price⟩ := differ hb earlier share
  have pk : 0 < b^k := Nat.pow_pos (by omega)
  let W := b^k*(z/b^k)
  have split := Nat.mod_add_div z (b^k)
  have remain := Nat.mod_lt z pk
  have le : W ≤ z := Nat.mul_div_le _ _
  have before : t < W := by
    unfold W
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pk).mp earlier
  have order : b^k ∣ W := Nat.dvd_mul_right _ _
  refine ⟨k,W,lo,hi,order,?_,?_,le,?_,price⟩
  · rintro ⟨n,eq⟩
    rw [Nat.pow_succ, Nat.mul_assoc] at eq
    exact exactOrder ⟨n,Nat.eq_of_mul_eq_mul_left pk eq⟩
  · have mult := Nat.dvd_trans (Nat.pow_dvd_pow b lo) order
    have := Nat.le_of_dvd (by omega : 0 < W-U) (Nat.dvd_sub mult div)
    omega
  unfold W; omega

end Classification.General.LowerWord
