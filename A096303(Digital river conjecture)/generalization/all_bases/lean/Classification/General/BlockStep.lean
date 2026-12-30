import Classification.General.BlockLift

/-! BlockPotentials (5). Every physical step is paid once. The three
    cases of a spatial carry use the top target, the initial zero
    interval, or the geometric bound from BlockJump. -/

namespace Classification.General.Block
open Mass OrderedCharge

variable {r : Obstruction.Row} {g e t x y n q s a : Nat} {D : Data} {c : Int}

theorem Graph.potential_upper (G : Graph r g D) (n e : Nat) (c : Int) (t x : Nat) :
    potential r D n e c t x ≤
      D.C * sumLevels (spatial (weight r.b) r.b n) (row r.b D x+1) := by
  rw [potential, sumLevels, Nat.mul_add]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left _ (G.price_le e c t x))
    (Nat.le_of_eq (Nat.mul_comm _ _))) _

theorem potential_lower (r : Obstruction.Row) (D : Data) (n e : Nat) (c : Int) (t x : Nat) :
    D.C * sumLevels (spatial (weight r.b) r.b n) (row r.b D x) ≤
      potential r D n e c t x := Nat.le_add_right _ _

private theorem big_increment (G : Graph r g D) (eq : row r.b D y = row r.b D x + (s+1)) :
    potential r D n e c (t+1) y - potential r D n e c t x ≤
      D.C * segment (weight r.b) r.b n (row r.b D x) (s+1) := by
  have up := G.potential_upper n e c (t+1) y
  rw [eq, Nat.add_assoc, sumLevels_split, Nat.mul_add] at up
  have low := potential_lower r D n e c t x
  apply Nat.sub_le_iff_le_add.mpr
  rw [Nat.add_comm (D.C * segment _ _ _ _ _)]
  exact Nat.le_trans up (Nat.add_le_add_right low _)

private theorem trial_large (hb : 2 ≤ r.b)
    (step : (y : Int) = Chart.positive r.b c t x)
    (eq : row r.b D y = row r.b D x + (s+1)) :
    trial r.b (t%r.b) (residue r.b D x) (offset r.b D c t x) =
      ↑((s+1)*D.size r.b+residue r.b D y : Nat) := by
  have ey := decompose r.b D y
  rw [eq, Nat.add_mul] at ey
  rw [trial_step hb D step]
  omega

private theorem regular_increment {p : Nat}
    (here : row r.b D y = row r.b D x ∧ price r D e c (t+1) y ≤ price r D e c t x + p ∨
      row r.b D y = row r.b D x + 1 ∧ price r D e c (t+1) y = 0 ∧ D.C ≤ price r D e c t x + p) :
    potential r D n e c (t+1) y - potential r D n e c t x ≤
      p * spatial (weight r.b) r.b n (row r.b D x) := by
  let W := spatial (weight r.b) r.b n (row r.b D x)
  apply Nat.sub_le_iff_le_add.mpr
  rw [Nat.add_comm (p * _), Nat.mul_comm p]
  unfold potential
  dsimp only
  rw [Nat.add_assoc, ← Nat.mul_add]
  rcases here with ⟨same, le⟩ | ⟨next, zero, price⟩
  · rw [same]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _
  · rw [zero, Nat.mul_zero, Nat.add_zero, next, sumLevels, Nat.mul_add, Nat.mul_comm D.C W]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ price) _

theorem Graph.step (G : Graph r g D) (hr : r ∈ Obstruction.rows)
    (big : JumpBounds r.b D) (he : e%r.groups = g)
    (step : (y : Int) = Chart.positive r.b c t x)
    (phase : Chart.Normal r.b c ⟨t, ↑x⟩ ↑(2^e*r.x : Nat))
    (after : Chart.Normal r.b c ⟨t+1, ↑y⟩ ↑(2^e*r.x : Nat))
    (hx : row r.b D x < r.b^n) (hy : row r.b D y < r.b^n) :
    Quote (weight r.b) (potential r D n e c (t+1) y - potential r D n e c t x)
      (D.S*levelMass (weight r.b) r.b n (row r.b D x))
      (↑(t%r.b) - offset r.b D c t x) := by
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) G.base
  have small : residue r.b D x < D.size r.b := Nat.mod_lt _ (size_pos D hb)
  have boundary := G.local_step (Nat.mod_lt t (by omega : 0 < r.b)) small
    (Nat.mod_lt _ G.period) (slot_phase hr he t) (legal hr D phase)
  by_cases lower : row r.b D y < row r.b D x
  · have le := Nat.le_trans (G.potential_upper n e c (t+1) y) (Nat.le_trans
      (Nat.mul_le_mul_left _ (sumLevels_mono _ lower)) (potential_lower r D n e c t x))
    simp [Quote, Compare, Nat.sub_eq_zero_of_le le]
  by_cases far : row r.b D x + 1 < row r.b D y ∨
      (row r.b D x < row r.b D y ∧ D.W ≤ residue r.b D y)
  · obtain ⟨s, eq⟩ := Nat.exists_eq_add_of_le
      (by omega : row r.b D x + 1 ≤ row r.b D y)
    rw [Nat.add_assoc, Nat.add_comm 1] at eq
    rw [eq] at hy
    have eBound := big.exponent hb small (by omega) (trial_large hb step eq)
    have cap := Quote.lower G.valid (big.price hb hy) eBound
    exact Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (big_increment G eq))) cap
  apply Quote.scale (G.payment _)
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (spatial_le hb G.valid hx))
  apply regular_increment
  by_cases same : row r.b D y = row r.b D x
  · refine Or.inl ⟨same, ?_⟩
    rw [same_target hb e step same]
    exact boundary
  · have next : row r.b D y = row r.b D x + 1 := by omega
    have tiny : residue r.b D y < D.W := by omega
    refine Or.inr ⟨next, G.price_zero hr he after tiny, ?_⟩
    have exit := trial_large (s := 0) hb step next
    rw [Nat.one_mul] at exit
    unfold target at boundary
    dsimp only at boundary
    rw [exit, if_neg (by omega), if_pos (by omega)] at boundary
    exact boundary

end Classification.General.Block
