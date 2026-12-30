import Classification.General.OrderedStep
import Classification.General.LinePortion

/-! Apply the phase and units-digit certificate to an exact portion of
    a speed-b witness. Only phases in the checked period are consulted. -/
namespace Classification.General.OrderedCharge

open Mass

def cycle (r : Obstruction.Row) (d : Nat) :=
  ∃ i < r.ell, 2^i*r.x % (r.b-1) = d

def phaseAt (r : Obstruction.Row) (e t : Nat) := 2^(t+e)*r.x % (r.b-1)

def potential (r : Obstruction.Row) (D : Data) (n e t x : Nat) :=
  integral (weight r.b) r.b D.A n D.S
    (D.atRow (x/r.b) (phaseAt r e t) (x%r.b))

variable {b n j x y t e i g lo hi : Nat} {c : Int} {r : Obstruction.Row}
  {D : Data} {f : Nat → Nat}

theorem phase_member (hr : r ∈ Obstruction.rows) (e t : Nat) : cycle r (phaseAt r e t) :=
  ⟨(t+e)%r.ell, Nat.mod_lt _ (Obstruction.row_period hr).pos,
    return_mod (Obstruction.row_period hr).hit _⟩

theorem phase_next (r : Obstruction.Row) (e t : Nat) :
    phaseAt r e (t+1) = double r.b (phaseAt r e t) := by
  rw [phaseAt, phaseAt, double, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.pow_succ',
    show t+1+e = (t+e).succ by omega]

theorem jump_eq (b x y : Nat) :
    jump b (x%b) (y%b) ((↑(y/b) : Int)-↑(x/b)) = (y : Int)-x := by
  have hx := Nat.div_add_mod x b
  have hy := Nat.div_add_mod y b
  rw [jump, Int.mul_sub, ← Int.ofNat_mul, ← Int.ofNat_mul]
  omega

private theorem digit_mod (hb : 2 ≤ b) (x : Nat) :
    ((b-1 : Nat) : Int) ∣ (digits b x : Int)-x := by
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.ofNat_emod, ← Int.ofNat_emod,
    digits_mod hb]

theorem jump_phase (hb : 2 ≤ r.b) (step : (y : Int) = Chart.positive r.b c t x)
    (normal : Chart.Normal r.b c ⟨t, ↑x⟩ ↑(2^e*r.x : Nat)) :
    (jump r.b (x%r.b) (y%r.b) ((↑(y/r.b) : Int)-↑(x/r.b))-1) % ↑(r.b-1) =
      ↑(phaseAt r e t) := by
  rw [jump_eq, phaseAt, Int.ofNat_emod, Nat.pow_add, Nat.mul_assoc, Int.ofNat_mul (2^t),
    Int.natCast_pow, Int.ofNat_two]
  unfold Chart.Normal at normal
  rw [← normal]
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  rw [show (y : Int)-x-1 - Chart.phase c ⟨t, ↑x⟩ =
      ((digits r.b x : Int)-x) - ((digits r.b t : Int)-t) by
        unfold Chart.positive at step
        simp only [Chart.phase]
        omega]
  exact Int.dvd_sub (digit_mod hb _) (digit_mod hb _)

/-- The price for one actual input. The relation between the two
    exponents is the equality in (5) with its signed coefficient. -/
theorem Certificate.charge (cert : Certificate r.b (cycle r) D) (hr : r ∈ Obstruction.rows)
    (cheap : c+j ≤ (D.p : Int)) (ht : t < r.b^n) (hx : x < r.b^(n+1))
    (step : (y : Int) = Chart.positive r.b c t x)
    (normal : Chart.Normal r.b c ⟨t, ↑x⟩ ↑(2^e*r.x : Nat)) :
    let z := weight r.b
    z.q^j * potential r D n e (t+1) y ≤ z.q^j * potential r D n e t x +
      z.n^j * D.S * levelMass z r.b n t := by
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) cert.base
  have bp : 0 < r.b := by omega
  have hq : x/r.b < r.b^n := by
    apply (Nat.div_lt_iff_lt_mul bp).mpr
    rwa [← Nat.pow_succ]
  have next : cycle r (double r.b (phaseAt r e t)) := by
    rw [← phase_next]
    exact phase_member hr _ _
  have edge := cert.step (phase_member hr e t) next (Nat.mod_lt x bp) (Nat.mod_lt y bp)
    hq (jump_phase hb step normal)
  have digit : digits r.b x = digits r.b (x/r.b) + x%r.b := digits_eq hb x
  have save : (digits r.b t : Int) + j ≤ (digits r.b (x/r.b) : Int) +
      ((D.p : Int) + ↑(x%r.b) -
        jump r.b (x%r.b) (y%r.b) ((↑(y/r.b) : Int)-↑(x/r.b))) := by
    rw [jump_eq]
    unfold Chart.positive at step
    omega
  have h := Quote.charge cert.valid edge (digits_power_bound hb hq) (digits_power_bound hb ht) save
  rw [Nat.mul_sub_left_distrib] at h
  dsimp only [potential]
  rw [phase_next, Nat.add_comm]
  exact Nat.sub_le_iff_le_add.mp h

theorem Certificate.portion (cert : Certificate r.b (cycle r) D) (hr : r ∈ Obstruction.rows)
    (cheap : c+j ≤ (D.p : Int)) (span : lo ≤ hi) (clock : hi ≤ r.b^n)
    (path : ExactPortion r.b c lo hi f) (phase : PortionPhase r.b c lo hi f ↑(2^e*r.x : Nat))
    (inside : ∀ t, lo ≤ t → t < hi → f t < r.b^(n+1)) :
    let z := weight r.b
    z.q^j * potential r D n e hi (f hi) ≤
      z.q^j * potential r D n e lo (f lo) + z.n^j*D.S*(geom z r.b)^n := by
  let z := weight r.b
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) cert.base
  have step (t : Nat) (low : lo ≤ t) (high : t < hi) :=
    cert.charge hr cheap (Nat.lt_of_lt_of_le high clock) (inside t low high)
      (path t low high) (phase t low (Nat.le_of_lt high))
  have sum (t : Nat) (low : lo ≤ t) (high : t ≤ hi) :
      z.q^j * potential r D n e t (f t) ≤ z.q^j * potential r D n e lo (f lo) +
        z.n^j*D.S*sumLevels (levelMass z r.b n) t := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le low
    clear low
    induction k with
    | zero => exact Nat.le_add_right _ _
    | succ k ih =>
      rw [← Nat.add_assoc, sumLevels, Nat.mul_add, ← Nat.add_assoc]
      exact Nat.le_trans (step _ (by omega) (by omega)) (Nat.add_le_add_right (ih (by omega)) _)
  have total := sumLevels_mono (levelMass z r.b n) clock
  rw [levelMass_total hb cert.valid] at total
  exact Nat.le_trans (sum hi span (Nat.le_refl _))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ total) _)

end Classification.General.OrderedCharge
