import Classification.General.BlockStep

/-! Sum the graph potential along exact portions. The temporal grid has
    k−1 more digits than the grid of spatial blocks, so their unnormalized
    integer mass units differ by (q^(b−1))^(k−1). -/

namespace Classification.General.Block
open Mass OrderedCharge

variable {z : Weight} {s t a m X Y : Nat} {e : Int}

private theorem pay_clock (hz : z.Valid) (price : Quote z X (Y*scaled z m s) e)
    (hs : s ≤ m) (ht : t ≤ m) (enough : (t : Int) ≤ s+e+a) :
    z.n^a * X ≤ z.q^a * Y * scaled z m t := by
  let i := (-e).toNat
  let j := e.toNat
  have lifted : Compare z X (Y*z.q^m) i (j+s) := by
    unfold Compare
    rw [Nat.pow_add, Nat.pow_add]
    calc
      _ = X*z.n^i*z.q^j*z.q^s := by ac_rfl
      _ ≤ Y*scaled z m s*z.q^i*z.n^j*z.q^s := Nat.mul_le_mul_right _ price
      _ = Y*(scaled z m s*z.q^s)*z.q^i*z.n^j := by ac_rfl
      _ = _ := by rw [scaled_exact hs]; ac_rfl
  have cmp := Compare.move hz lifted (by unfold i j; omega : i+t ≤ a+(j+s))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hz.qpos (n := t))
  calc
    _ = X*z.n^a*z.q^t := by ac_rfl
    _ ≤ Y*z.q^m*z.q^a*z.n^t := cmp
    _ = z.q^a*Y*(z.n^t*z.q^m) := by ac_rfl
    _ = _ := by rw [← scaled_exact ht]; ac_rfl

variable {r : Obstruction.Row} {D : Data} {g n x y l lo hi : Nat} {c : Int}
  {f : Nat → Nat}

def scale (b : Nat) (D : Data) (a : Nat) := (b-1)^a * (b^(b-1))^(D.k-1)

theorem row_lt (hb : 2 ≤ r.b) (hx : x < r.b^(n+D.k)) : row r.b D x < r.b^n := by
  apply (Nat.div_lt_iff_lt_mul (size_pos D hb)).mpr
  rwa [Data.size, ← Nat.pow_add]

theorem Graph.charge (G : Graph r g D) (hr : r ∈ Obstruction.rows)
    (big : JumpBounds r.b D) (he : l%r.groups = g) (cheap : c ≤ a)
    (step : (y : Int) = Chart.positive r.b c t x)
    (phase : Chart.Normal r.b c ⟨t, ↑x⟩ ↑(2^l*r.x : Nat))
    (after : Chart.Normal r.b c ⟨t+1, ↑y⟩ ↑(2^l*r.x : Nat))
    (hx : x < r.b^(n+D.k)) (hy : y < r.b^(n+D.k))
    (ht : t < r.b^(n+(D.k-1))) :
    scale r.b D a * potential r D n l c (t+1) y ≤
    scale r.b D a * potential r D n l c t x +
      r.b^a*D.S*levelMass (weight r.b) r.b (n+(D.k-1)) t := by
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) G.base
  have start := row_lt hb hx
  have quote := G.step hr big he step phase after start (row_lt hb hy)
  let z := weight r.b
  let pad := (z.q^(r.b-1))^(D.k-1)
  have raised := Quote.scale quote (Nat.le_refl (_ * pad))
  rw [Nat.mul_assoc D.S, ← levelMass_scale hb z start (D.k-1)] at raised
  have eq := digits_eq hb t
  have save : (digits r.b t : Int) ≤ digits r.b (row r.b D x) +
      (↑(t%r.b) - offset r.b D c t x) + a := by
    unfold offset
    omega
  have room : row r.b D x < r.b^(n+(D.k-1)) :=
    Nat.lt_of_lt_of_le start (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
  have cap := pay_clock G.valid raised (digits_power_bound hb room)
    (digits_power_bound hb ht) save
  rw [Nat.mul_comm _ pad, ← Nat.mul_assoc, Nat.mul_sub] at cap
  rw [Nat.add_comm (scale _ _ _ * potential _ _ _ _ _ t x)]
  exact Nat.sub_le_iff_le_add.mp cap

theorem Graph.path (G : Graph r g D) (hr : r ∈ Obstruction.rows)
    (big : JumpBounds r.b D) (he : l%r.groups = g) (cheap : c ≤ a)
    (span : lo ≤ hi) (bound : hi ≤ r.b^(n+(D.k-1)))
    (path : ExactPortion r.b c lo hi f) (phase : PortionPhase r.b c lo hi f ↑(2^l*r.x : Nat))
    (inside : ∀ i, lo ≤ i → i ≤ hi → f i < r.b^(n+D.k)) :
    scale r.b D a * potential r D n l c hi (f hi) ≤
      scale r.b D a * potential r D n l c lo (f lo) +
      r.b^a*D.S*(geom (weight r.b) r.b)^(n+(D.k-1)) := by
  let z := weight r.b
  let N := n+(D.k-1)
  have partialSum (i : Nat) (low : lo ≤ i) (high : i ≤ hi) :
      scale r.b D a * potential r D n l c i (f i) ≤
      scale r.b D a * potential r D n l c lo (f lo) +
      r.b^a*D.S*sumLevels (levelMass z r.b N) i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le low
    clear low
    induction k with
    | zero => exact Nat.le_add_right _ _
    | succ k ih =>
      have step := G.charge hr big he cheap (path (lo+k) (by omega) (by omega))
        (phase _ (by omega) (by omega)) (phase _ (by omega) (by omega))
        (inside _ (by omega) (by omega)) (inside _ (by omega) (by omega)) (by omega)
      rw [← Nat.add_assoc, sumLevels, Nat.mul_add, ← Nat.add_assoc]
      exact Nat.le_trans step (Nat.add_le_add_right (ih (by omega)) _)
  have hb := G.base
  have total := sumLevels_mono (levelMass z r.b N) bound
  rw [levelMass_total (by omega) G.valid] at total
  exact Nat.le_trans (partialSum hi span (Nat.le_refl _))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ total) _)

end Classification.General.Block
