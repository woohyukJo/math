import Classification.General.RevBlockGraph

/-! Lift the reverse one-slot price to arbitrary consecutive spatial
blocks. Apply the existing jump estimates, now with the actual signed
displacement, so downward corrections with unchanged phase are allowed. -/
namespace Classification.General.RevBlock

open Mass Block
open OrderedCharge (Quote Compare weight)

variable {r : Obstruction.Row} {D : Data} {s e t u n x y p : Nat} {A : Int}

def price (r : Obstruction.Row) (D : Data) (e t x : Nat) :=
  D.table (residue r.b D x) (index r e t)

def potential (r : Obstruction.Row) (D : Data) (n e t x : Nat) :=
  let q := row r.b D x
  D.C * sumLevels (spatial (weight r.b) r.b n) q +
    spatial (weight r.b) r.b n q * price r D e t x

theorem lower (r : Obstruction.Row) (D : Data) (n e t x : Nat) :
    D.C * sumLevels (spatial (weight r.b) r.b n) (row r.b D x) ≤
      potential r D n e t x := Nat.le_add_right _ _

theorem Graph.upper (G : Graph r D) (n e t x : Nat) :
    potential r D n e t x ≤
      D.C * sumLevels (spatial (weight r.b) r.b n) (row r.b D x+1) := by
  have hb := G.base
  have low : residue r.b D x < D.size r.b := Nat.mod_lt _ (size_pos D (by omega))
  have hi : index r e t < r.ell := Nat.mod_lt _ G.period
  rw [potential,sumLevels,Nat.mul_add]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left _ (G.bound _ low _ hi))
    (Nat.le_of_eq (Nat.mul_comm _ _))) _

private theorem big_increment (G : Graph r D) (eq : row r.b D y = row r.b D x + (s+1)) :
    potential r D n e (t+1) y - potential r D n e t x ≤
      D.C * segment (weight r.b) r.b n (row r.b D x) (s+1) := by
  have up := G.upper n e (t+1) y
  rw [eq, Nat.add_assoc, sumLevels_split, Nat.mul_add] at up
  have low := lower r D n e t x
  apply Nat.sub_le_iff_le_add.mpr
  rw [Nat.add_comm (D.C * segment _ _ _ _ _)]
  exact Nat.le_trans up (Nat.add_le_add_right low _)

private theorem trial_large (eq : row r.b D y = row r.b D x + (s+1)) :
    trial r.b 0 (residue r.b D x) (actual r.b D x y) =
      ↑((s+1)*D.size r.b+residue r.b D y : Nat) := by
  have ey := decompose r.b D y
  rw [eq, Nat.add_mul] at ey
  rw [trial_step]
  omega

private theorem regular_increment
    (here : row r.b D y = row r.b D x ∧ price r D e (t+1) y ≤ price r D e t x + p ∨
      row r.b D y = row r.b D x + 1 ∧ price r D e (t+1) y = 0 ∧ D.C ≤ price r D e t x + p) :
    potential r D n e (t+1) y - potential r D n e t x ≤
      p * spatial (weight r.b) r.b n (row r.b D x) := by
  let W := spatial (weight r.b) r.b n (row r.b D x)
  apply Nat.sub_le_iff_le_add.mpr
  rw [Nat.add_comm (p * _), Nat.mul_comm p]
  unfold potential
  dsimp only
  rw [Nat.add_assoc, ← Nat.mul_add]
  rcases here with ⟨same, le⟩ | ⟨next, zero, cost⟩
  · rw [same]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _
  · rw [zero, Nat.mul_zero, Nat.add_zero, next, sumLevels, Nat.mul_add, Nat.mul_comm D.C W]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _

theorem Graph.step (G : Graph r D) (hr : r ∈ Obstruction.rows)
    (big : JumpBounds r.b D)
    (same : (y:Int)%↑(r.b-1) = Chart.positive r.b (-A) u x % ↑(r.b-1))
    (phase : ((x:Int)-u-A+1) % ↑(r.b-1) = (-(↑(2^(e+t)*r.x : Nat) : Int)) % ↑(r.b-1))
    (hx : row r.b D x < r.b^n) (hy : row r.b D y < r.b^n) :
    Quote (weight r.b) (potential r D n e (t+1) y - potential r D n e t x)
      (D.S*levelMass (weight r.b) r.b n (row r.b D x))
      (-actual r.b D x y) := by
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) G.base
  have small : residue r.b D x < D.size r.b := Nat.mod_lt _ (size_pos D hb)
  by_cases down : row r.b D y < row r.b D x
  · have le := Nat.le_trans (G.upper n e (t+1) y) (Nat.le_trans
      (Nat.mul_le_mul_left _ (sumLevels_mono _ down)) (lower r D n e t x))
    simp [Quote,Compare,Nat.sub_eq_zero_of_le le]
  by_cases far : row r.b D x + 1 < row r.b D y ∨
      (row r.b D x < row r.b D y ∧ D.W ≤ residue r.b D y)
  · obtain ⟨s, eq⟩ := Nat.exists_eq_add_of_le
      (by omega : row r.b D x + 1 ≤ row r.b D y)
    rw [Nat.add_assoc, Nat.add_comm 1] at eq
    rw [eq] at hy
    have eBound := big.exponent hb small (by omega) (trial_large eq)
    rw [Int.ofNat_zero,Int.zero_sub] at eBound
    have cap := Quote.lower G.valid (big.price hb hy) eBound
    exact Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (big_increment G eq))) cap
  apply Quote.scale (G.payment _)
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (spatial_le hb G.valid hx))
  apply regular_increment
  by_cases eq : row r.b D y = row r.b D x
  · refine .inl ⟨eq,?_⟩
    have move : trial r.b 0 (residue r.b D x) (actual r.b D x y) = ↑(residue r.b D y) := by
      rw [trial_step]
      have h := decompose r.b D y
      rw [eq] at h
      omega
    have edge := G.all_edges small (Nat.mod_lt _ G.period) (legal hr D same phase) move
    have bound : residue r.b D y < D.size r.b := Nat.mod_lt _ (size_pos D hb)
    rw [target,if_neg (by omega)] at edge
    rw [price,index_step]
    exact edge
  have eq' : row r.b D y = row r.b D x + 1 := by omega
  have lo : residue r.b D y < D.W := by omega
  refine .inr ⟨eq',G.zero _ lo _ (Nat.mod_lt _ G.period),?_⟩
  have edge := G.all_edges small (Nat.mod_lt _ G.period) (legal hr D same phase) (trial_large (s:=0) eq')
  rw [target,if_pos (by rw [Nat.one_mul]; omega)] at edge
  exact edge

end Classification.General.RevBlock
