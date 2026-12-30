import Classification.General.Increasing

/-!
Simultaneous increasing rows for FastPlacement §2. Each entry is paired
with its own residue at row J. Thus a single schedule of at most M carries
can handle all labels without selecting an entry from any one label.
-/

namespace Classification.General

variable {b M J : Nat}

/-- One multiplier for all labels. The endpoint offset can vary with the
label, and the padding is chosen after all of these offsets are known. -/
structure JointIncreasingBlock (b J : Nat) {M : Nat} (a y z : Fin M → Nat) (v Z : Nat) :
    Prop where
  pos : 0 < Z
  multiple : b-1 ∣ Z
  initial : ∀ j, 0 < j → j < J → digits b (j*Z) = v
  bound : ∀ i, y i ≤ z i
  meet : ∀ l : Nat, (∀ i, z i < b^l) → v ≤ l →
    ∃ d : Nat, l < d ∧ d + v = Z*b^l+1 ∧ d % (b-1) = 1 ∧
      ∀ i, term b d (a i*(Z*b^l)+y i) (2*J-a i) = 2*J*(Z*b^l)+z i

/-- Free rows begin at J. Pair the offset of each entry at J with its
least nonnegative residue, so equal residues give identical references. -/
theorem joint_row_merge (hb : 3 ≤ b) (hJ : 4*M ≤ J)
    (a y : Fin M → Nat) (ha : ∀ i, a i ≤ J) :
    ∃ L : Nat → Nat, (∀ j, b-1 ∣ L j) ∧
      (∀ j, (j < J ∨ 2*J ≤ j ∨ b ∣ j) → L j = 0) ∧
      ∀ i k, term b 1 (y i) (J-a i) % (b-1) = term b 1 (y k) (J-a k) % (b-1) →
        rowRun b L (a i) (y i) (2*J-a i) = rowRun b L (a k) (y k) (2*J-a k) := by
  let q := fun i => term b 1 (y i) (J-a i)
  obtain ⟨L, hd, hs, hm⟩ := merge_pairs (by omega : 2 ≤ b) J q
    (fun i => q i % (b-1)) (fun _ => (Nat.mod_mod _ _).symm)
  have run (i : Fin M) : rowRun b L (a i) (y i) (2*J-a i) =
      rowRun b L J (q i % (b-1)) J := by
    have hi := ha i
    have hz : ∀ r, r < J-a i → L (a i+r) = 0 := fun r hr => hs _ (.inl (by omega))
    rw [show 2*J-a i = (J-a i)+J by omega, rowRun_add, rowRun_zero hz, Nat.add_sub_of_le hi]
    exact rowRun_eq_of_le hJ (hm i)
  refine ⟨L, hd, fun j hj => hs j (by omega), ?_⟩
  intro i k h
  change q i % (b-1) = q k % (b-1) at h
  rw [run i, run k, h]

/-- Choose every endpoint before choosing the common baseline. This works
also for the empty family, since no reference index is needed. -/
theorem joint_increasing_exists (hb : 3 ≤ b) (hJ : 4*M ≤ J) (a y : Fin M → Nat)
    (ha : ∀ i, 0 < a i ∧ a i ≤ J) :
    ∃ (z : Fin M → Nat) (v0 : Nat),
      (∀ i k, term b 1 (y i) (J-a i) % (b-1) = term b 1 (y k) (J-a k) % (b-1) →
        z i = z k) ∧
      ∀ v : Nat, v0 ≤ v → b-1 ∣ v → ∃ Z : Nat, JointIncreasingBlock b J a y z v Z := by
  have hb2 : 2 ≤ b := by omega
  obtain ⟨L, hdiv, hsupp, hmerge⟩ := joint_row_merge hb hJ a y (fun i => (ha i).2)
  let z := fun i => rowRun b L (a i) (y i) (2*J-a i)
  obtain ⟨v0, interp⟩ := interpolate hb2 (2*J) (fun j => (L j : Int))
    (fun j _ _ => Int.ofNat_dvd.mpr (hdiv j))
    (fun j _ hj => congrArg Int.ofNat (row_merge_repeat hb hsupp j hj))
  refine ⟨z, v0, hmerge, ?_⟩
  intro v hv hdv
  obtain ⟨Z, hp, hZ, sums⟩ := interp v hv hdv
  have hs (j : Nat) (hj : 0 < j) (hj' : j ≤ 2*J) : digits b (j*Z) = v + L j := by
    have := sums j hj hj'
    omega
  refine ⟨Z, hp, hZ, ?_, fun i => rowRun_mono b L (a i) (y i) (Nat.zero_le _), ?_⟩
  · intro j hj hj'
    rw [hs j hj (by omega), hsupp j (.inl hj'), Nat.add_zero]
  · intro l hl hv'
    obtain ⟨d, hlarge, hd, hm⟩ := increasing_drift hb hp hZ hdv hv'
    refine ⟨d, hlarge, hd, hm, ?_⟩
    intro i
    have hi := ha i
    have ht : a i + (2*J-a i) = 2*J := Nat.add_sub_of_le (by omega)
    have hlow (r : Nat) (hr : r < 2*J-a i) : rowRun b L (a i) (y i) r < b^l :=
      Nat.lt_of_le_of_lt (rowRun_mono _ _ _ _ (Nat.le_of_lt hr)) (hl i)
    rw [term_rowRun hb2 rfl hd hs hi.1 (Nat.le_of_eq ht) hlow, ht]

/-- Choose one correction per entry, allowing the corrected residues η to
differ across labels. Only entries with the same corrected residue require
a common endpoint. -/
theorem joint_increasing_of_cycle (hb : 3 ≤ b) {α m K t : Nat}
    (hD : b-1 = 2^α*m) (hm : m % 2 = 1) (hJ : 4*M ≤ J) (hK : K+α ≤ J)
    (a y k ζ η : Fin M → Nat) (ha : ∀ i, 0 < a i ∧ a i+k i = K)
    (hy : ∀ i, (y i+1) % m = 2^t*ζ i % m)
    (hk : ∀ i, 2^(k i)*ζ i % m = η i % m) :
    ∃ (z : Fin M → Nat) (v0 : Nat), (∀ i j, η i % m = η j % m → z i = z j) ∧
      ∀ v : Nat, v0 ≤ v → b-1 ∣ v → ∃ Z : Nat, JointIncreasingBlock b J a y z v Z := by
  have eq (i : Fin M) : 2^(J-a i)*(y i+1) % m = 2^(J-K+t)*(η i % m) % m := by
    have hi := (ha i).2
    rw [← Nat.mul_mod_mod, hy i, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.pow_add,
        show J-a i+t = J-K+t+k i by omega, Nat.pow_add, Nat.mul_assoc,
        ← Nat.mul_mod_mod, hk i]
  obtain ⟨z, v0, merge, choose⟩ := joint_increasing_exists hb hJ a y
    (fun i => ⟨(ha i).1, by have := (ha i).2; omega⟩)
  refine ⟨z, v0, ?_, choose⟩
  intro i j heq
  have hi := (ha i).2
  have hj := (ha j).2
  apply merge i j
  apply increasing_phase (by omega) hD hm (by omega) (by omega)
  rw [eq i, eq j, heq]

/-- Select the common baseline after bounding the middle digit field. -/
theorem joint_increasing_power (hb : 2 ≤ b) {v0 p : Nat} {a y z : Fin M → Nat}
    (choose : ∀ v : Nat, v0 ≤ v → b-1 ∣ v → ∃ Z : Nat, JointIncreasingBlock b J a y z v Z)
    (hp : v0 ≤ p) : ∃ Z : Nat, JointIncreasingBlock b J a y z ((b-1)*b^p) Z := by
  apply choose _ _ (Nat.dvd_mul_right _ _)
  exact Nat.le_trans (Nat.le_trans hp (Nat.le_of_lt (pow_grows hb p)))
    (Nat.le_mul_of_pos_left _ (by omega))

end Classification.General
