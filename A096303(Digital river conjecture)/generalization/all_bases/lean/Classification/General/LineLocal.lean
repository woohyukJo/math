import Classification.General.LineInterior

/-! Constant extension and clipping of an interior exact line portion.
Only the margin at the ends is lost when taking its own local record. -/
namespace Classification.General.LinePortion

variable {lo hi B S M E Q : Nat} {f : Nat → Nat}

private theorem attained (ord : lo ≤ hi) (S t : Nat) (f : Nat → Nat) :
    ∃ r, lo ≤ r ∧ r ≤ hi ∧ r ≤ max lo t ∧ portionRecord S lo hi f t = min S (f r) := by
  induction t with
  | zero => exact ⟨lo, Nat.le_refl _, ord, Nat.le_max_left _ _, rfl⟩
  | succ t ih =>
    obtain ⟨r, hl, hr, ht, he⟩ := ih
    rw [portionRecord, he]
    by_cases le : min S (f r) ≤ min S (f (min hi (max lo (t+1))))
    · exact ⟨min hi (max lo (t+1)), by omega, by omega, by omega, Nat.max_eq_right le⟩
    exact ⟨r, hl, hr, by omega, Nat.max_eq_left (by omega)⟩

private theorem includes (ord : lo ≤ hi) (S t : Nat) (f : Nat → Nat) :
    min S (f (min hi (max lo t))) ≤ portionRecord S lo hi f t := by
  cases t with
  | zero =>
    rw [Nat.max_eq_left (Nat.zero_le _), Nat.min_eq_right ord, portionRecord]
    exact Nat.le_refl _
  | succ t =>
    rw [portionRecord]
    exact Nat.le_max_right _ _

/-- The record is taken on the shortened portion itself. Its two
constant extensions cost at most Q additional position units. -/
theorem local_band (inside : M+M ≤ B) (margin : S*M ≤ B*Q)
    (below : ∀ t, M ≤ t → t+M ≤ B → f t ≤ S)
    (error : ∀ t, M ≤ t → t+M ≤ B → ((B : Int)*↑(f t)-(S : Int)*t).natAbs ≤ B*E) :
    Band 0 0 B S (E+Q) (portionRecord S M (B-M) f) := by
  have ord : M ≤ B-M := by omega
  constructor
  · intro t ht
    let r := min (B-M) (max M t)
    have lower : M ≤ r := by unfold r; omega
    have upper : r+M ≤ B := by unfold r; omega
    have value : f r ≤ portionRecord S M (B-M) f t := by
      have h : min S (f r) ≤ _ := includes ord S t f
      rwa [Nat.min_eq_right (below r lower upper)] at h
    have covered := Nat.mul_le_mul_left B value
    have delta := Nat.mul_le_mul_left S (by unfold r; omega : t ≤ r+M)
    rw [Nat.mul_add] at delta
    have he := error r lower upper
    rw [← Int.ofNat_mul, ← Int.ofNat_mul] at he
    rw [Nat.zero_add, Nat.mul_zero, Nat.zero_add, Nat.mul_add B E]
    omega
  · intro t _
    obtain ⟨r, hl, hr, ht, high⟩ := attained ord S t f
    have value := Nat.mul_le_mul_left B (by omega : portionRecord S M (B-M) f t ≤ f r)
    have delta := Nat.mul_le_mul_left S (by omega : r ≤ t+M)
    rw [Nat.mul_add] at delta
    have he := error r hl (by omega)
    rw [← Int.ofNat_mul, ← Int.ofNat_mul] at he
    rw [Nat.zero_add, Nat.mul_zero, Nat.zero_add, Nat.mul_add B E]
    omega

/-- A finite exact witness to relative accuracy four cells at depth k,
including its own uniformly extended record on the full time interval. -/
structure Witness (b p j k : Nat) (c : Int) (allow : Int → Prop) (f : Nat → Nat) : Prop where
  time : k ≤ p
  position : k ≤ j
  inside : b^(p-k)+b^(p-k) < b^p
  exactSteps : ExactPortion b c (b^(p-k)) (b^p-b^(p-k)) f
  labels : Projection.Phases b c allow (b^(p-k)) (b^p-b^(p-k)) f
  inputs : ∀ t, b^(p-k) ≤ t → t+b^(p-k) ≤ b^p → 0 < f t ∧ f t < b^j
  accuracy : ∀ t, b^(p-k) ≤ t → t+b^(p-k) ≤ b^p →
    ((↑(b^p : Nat) : Int)*↑(f t) - ↑(b^j : Nat)*t).natAbs ≤ b^p*(3*b^(j-k))
  record : Band 0 0 (b^p) (b^j) (4*b^(j-k))
    (portionRecord (b^j) (b^(p-k)) (b^p-b^(p-k)) f)

end Classification.General.LinePortion
