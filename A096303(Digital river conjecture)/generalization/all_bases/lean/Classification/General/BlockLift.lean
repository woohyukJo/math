import Classification.General.BlockJump

/-! Read a graph edge from an exact physical comparison. The clock word
    index and the high spatial prefix are constant until the corresponding
    boundary is crossed. -/
namespace Classification.General.Block
open Mass OrderedCharge

def index (r : Obstruction.Row) (e t : Nat) := (t+e)%r.ell
def row (b : Nat) (D : Data) (x : Nat) := x / D.size b
def residue (b : Nat) (D : Data) (x : Nat) := x % D.size b
def offset (b : Nat) (D : Data) (c : Int) (t x : Nat) : Int :=
  digits b (row b D x) + c - digits b (t/b)

def price (r : Obstruction.Row) (D : Data) (e : Nat) (c : Int) (t x : Nat) :=
  internal r D (offset r.b D c t x) (t%r.b) (residue r.b D x) (index r e t)

def potential (r : Obstruction.Row) (D : Data) (n e : Nat) (c : Int) (t x : Nat) :=
  let q := row r.b D x
  D.C * sumLevels (spatial (weight r.b) r.b n) q +
    spatial (weight r.b) r.b n q * price r D e c t x

variable {r : Obstruction.Row} {g b e t i u x y n : Nat} {D : Data} {c : Int}

theorem size_pos (D : Data) (hb : 2 ≤ b) : 0 < D.size b := Nat.pow_pos (by omega)

theorem decompose (b : Nat) (D : Data) (x : Nat) :
    row b D x*D.size b + residue b D x = x := by
  rw [row, residue, Nat.mul_comm, Nat.div_add_mod]

theorem row_digits (hb : 2 ≤ b) (D : Data) (x : Nat) :
    digits b x = digits b (row b D x) + digits b (residue b D x) := by
  have small := Nat.mod_lt x (size_pos D hb)
  have d := digits_prefix hb (row b D x) D.k (residue b D x) small
  rwa [show row b D x*b^D.k + residue b D x = x from decompose b D x] at d

theorem index_step (r : Obstruction.Row) (e t : Nat) :
    index r e (t+1) = advance r (index r e t) := by
  rw [index, advance, index, Nat.mod_add_mod, show t+1+e = t+e+1 by omega]

theorem slot_phase (hr : r ∈ Obstruction.rows) (he : e%r.groups = g) (t : Nat) :
    Slot r g (index r e t) (t%r.b) := by
  intro hd
  rw [index, Nat.mod_mod_of_dvd _ (Obstruction.row_groups hr).2.1, ← he,
    Nat.mod_add_mod, ← Nat.add_mod_mod e (t%r.b), Nat.mod_mod_of_dvd _ hd,
    Nat.add_mod_mod, Nat.add_comm t e]

private theorem high_phase (hb : 2 ≤ b) (q k : Nat) :
    ((b-1 : Nat) : Int) ∣ (digits b q : Int)-↑(q*b^k : Nat) := by
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.ofNat_emod, ← Int.ofNat_emod, ← digits_mod hb (q*b^k), digits_shift hb]

theorem legal (hr : r ∈ Obstruction.rows) (D : Data)
    (phase : Chart.Normal r.b c ⟨t, ↑x⟩ ↑(2^e*r.x : Nat)) :
    Legal r (residue r.b D x) (index r e t) (t%r.b) (offset r.b D c t x) := by
  have := (Obstruction.row_radix hr).1
  have hb : 2 ≤ r.b := by omega
  have clock := high_phase hb (t/r.b) 1
  rw [Nat.pow_one] at clock
  have time := Nat.div_add_mod t r.b
  rw [Nat.mul_comm r.b] at time
  have pos := decompose r.b D x
  rw [Legal, index, return_mod (Obstruction.row_period hr).hit,
    Int.ofNat_emod (2^(t+e)*r.x), Nat.pow_add, Nat.mul_assoc, Int.ofNat_mul (2^t),
    Int.natCast_pow, Int.ofNat_two]
  unfold Chart.Normal at phase
  rw [← phase, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have eq : (↑(residue r.b D x) + offset r.b D c t x - ↑(t%r.b) - 1) -
      Chart.phase c ⟨t, ↑x⟩ =
      ((digits r.b (row r.b D x) : Int) - ↑(row r.b D x*D.size r.b : Nat)) -
      ((digits r.b (t/r.b) : Int) - ↑(t/r.b*r.b : Nat)) := by
    simp only [offset, Chart.phase]
    omega
  rw [eq]
  exact Int.dvd_sub (high_phase hb (row r.b D x) D.k) clock

theorem trial_step (hb : 2 ≤ b) (D : Data)
    (step : (y : Int) = Chart.positive b c t x) :
    trial b (t%b) (residue b D x) (offset b D c t x) =
      (y : Int) - ↑(row b D x*D.size b : Nat) := by
  have := decompose b D x
  rw [Chart.positive, row_digits hb D x, digits_eq hb t] at step
  unfold trial offset
  omega

private theorem next_word (ht : t%b+1 < b) : (t+1)/b = t/b := by
  have eq := Nat.div_add_mod t b
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; omega
  rw [Nat.succ_mul, Nat.mul_comm (t/b)]
  omega

theorem same_target (hb : 2 ≤ r.b) (e : Nat)
    (step : (y : Int) = Chart.positive r.b c t x)
    (same : row r.b D y = row r.b D x) :
    price r D e c (t+1) y =
      target r D (offset r.b D c t x) (t%r.b) (residue r.b D x) (index r e t) := by
  have ey := decompose r.b D y
  rw [same] at ey
  have hy : residue r.b D y < D.size r.b := Nat.mod_lt _ (size_pos D hb)
  have tr : trial r.b (t%r.b) (residue r.b D x) (offset r.b D c t x) =
      (residue r.b D y : Int) := by
    rw [trial_step hb D step]
    omega
  unfold target
  dsimp only
  rw [tr, if_neg (by omega), if_neg (by omega), Int.toNat_ofNat,
    price, index_step, ← Nat.mod_add_mod t r.b 1, internal]
  have ht := Nat.mod_lt t (by omega : 0 < r.b)
  by_cases here : t%r.b+1 < r.b
  · rw [Nat.mod_eq_of_lt here, if_neg (Nat.succ_ne_zero _), offset, same,
      next_word here]
    rfl
  · rw [show t%r.b+1 = r.b by omega, Nat.mod_self, if_pos rfl, Nat.sub_self, remaining]

theorem Graph.price_le (G : Graph r g D) (e : Nat) (c : Int) (t x : Nat) :
    price r D e c t x ≤ D.C :=
  G.internal_le (Nat.mod_lt _ (size_pos D (Nat.le_trans (by decide) G.base)))
    (Nat.mod_lt _ G.period) _ _

theorem Graph.price_zero (G : Graph r g D) (hr : r ∈ Obstruction.rows)
    (he : e%r.groups = g) (phase : Chart.Normal r.b c ⟨t, ↑x⟩ ↑(2^e*r.x : Nat))
    (small : residue r.b D x < D.W) : price r D e c t x = 0 :=
  G.fresh (Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) G.base))
    small (Nat.mod_lt _ G.period) (slot_phase hr he _) (legal hr D phase)

end Classification.General.Block
