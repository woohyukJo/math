import Classification.General.OrderedRoster
import Classification.General.DigitBand

/-!
An explicit short-clock inequality using the existing ordered
potential. The real comparison price may exceed the table price.
We retain the exact mass of the clock prefix instead of replacing
it by the mass of the whole word.
-/
namespace Classification.General.OrderedCharge
open Mass

variable {z : Weight} {n X Y u v j s t x y e lo hi : Nat} {a c : Int}
  {r : Obstruction.Row} {D : Data} {f : Nat → Nat}

theorem Quote.both (hz : z.Valid) (h : Quote z X (Y*scaled z n s) a)
    (hs : s ≤ n) (ht : t ≤ n) (save : (t:Int)+j ≤ (s:Int)+a+u) :
    z.q^j*z.n^u * X ≤ z.n^j*z.q^u * Y * scaled z n t := by
  let i := (-a).toNat
  let l := a.toNat
  have raised : Compare z X (Y*z.q^n) i (l+s) := by
    unfold Compare
    rw [Nat.pow_add,Nat.pow_add]
    calc
      _ = X*z.n^i*z.q^l*z.q^s := by ac_rfl
      _ ≤ Y*scaled z n s*z.q^i*z.n^l*z.q^s := Nat.mul_le_mul_right _ h
      _ = Y*(scaled z n s*z.q^s)*z.q^i*z.n^l := by ac_rfl
      _ = _ := by rw [scaled_exact hs]; ac_rfl
  have out := Compare.move hz raised (by unfold i l;omega : i+(j+t) ≤ u+(l+s))
  simp only [Compare,Nat.pow_add] at out
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hz.qpos (n:=t))
  calc
    _ = X*z.n^u*(z.q^j*z.q^t) := by ac_rfl
    _ ≤ Y*z.q^n*z.q^u*(z.n^j*z.n^t) := out
    _ = z.n^j*z.q^u*Y*(z.n^t*z.q^n) := by ac_rfl
    _ = _ := by rw [← scaled_exact ht]; ac_rfl

theorem Certificate.adjusted_charge (cert : Certificate r.b (cycle r) D)
    (hr : r ∈ Obstruction.rows) (cost : c+j ≤ (D.p:Int)+u)
    (ht : t < r.b^n) (hx : x < r.b^(n+1))
    (step : (y : Int) = Chart.positive r.b c t x)
    (normal : Chart.Normal r.b c ⟨t, ↑x⟩ ↑(2^e*r.x : Nat)) :
    let z := weight r.b
    z.q^j*z.n^u * potential r D n e (t+1) y ≤ z.q^j*z.n^u * potential r D n e t x +
      z.n^j*z.q^u * D.S * levelMass z r.b n t := by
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
        jump r.b (x%r.b) (y%r.b) ((↑(y/r.b) : Int)-↑(x/r.b))) + u := by
    rw [jump_eq]
    unfold Chart.positive at step
    omega
  have h := Quote.both cert.valid edge (digits_power_bound hb hq) (digits_power_bound hb ht) save
  rw [Nat.mul_sub_left_distrib] at h
  dsimp only [potential]
  rw [phase_next, Nat.add_comm]
  exact Nat.sub_le_iff_le_add.mp h

theorem Certificate.prefix (cert : Certificate r.b (cycle r) D) (hr : r ∈ Obstruction.rows)
    (cost : c+j ≤ (D.p:Int)+u) (span : lo ≤ hi) (clock : hi ≤ r.b^n)
    (path : ExactPortion r.b c lo hi f) (phase : PortionPhase r.b c lo hi f ↑(2^e*r.x : Nat))
    (inside : ∀ t, lo ≤ t → t < hi → f t < r.b^(n+1)) :
    let z := weight r.b
    z.q^j*z.n^u * potential r D n e hi (f hi) ≤
      z.q^j*z.n^u * potential r D n e lo (f lo) +
      z.n^j*z.q^u*D.S*cumulative z r.b n hi := by
  let z := weight r.b
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) cert.base
  have step (t : Nat) (low : lo ≤ t) (high : t < hi) :=
    cert.adjusted_charge hr cost (Nat.lt_of_lt_of_le high clock) (inside t low high)
      (path t low high) (phase t low (Nat.le_of_lt high))
  have sum (t : Nat) (low : lo ≤ t) (high : t ≤ hi) :
      z.q^j*z.n^u * potential r D n e t (f t) ≤ z.q^j*z.n^u * potential r D n e lo (f lo) +
        z.n^j*z.q^u*D.S*sumLevels (levelMass z r.b n) t := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le low
    clear low
    induction k with
    | zero => exact Nat.le_add_right _ _
    | succ k ih =>
      rw [← Nat.add_assoc, sumLevels, Nat.mul_add, ← Nat.add_assoc]
      exact Nat.le_trans (step _ (by omega) (by omega)) (Nat.add_le_add_right (ih (by omega)) _)
  dsimp only
  rw [← levelMass_cumulative hb cert.valid clock]
  exact sum _ span (Nat.le_refl _)

theorem Certificate.upper_end (cert : Certificate r.b (cycle r) D)
    (hit : r.b^(n+1) ≤ y) :
    D.S*kept (weight r.b) r.b D.A n ≤ potential r D n e hi y := by
  have base := cert.base
  have enough : r.b^n ≤ y/r.b := (Nat.le_div_iff_mul_le (by omega : 0 < r.b)).mpr
    (by rwa [← Nat.pow_succ])
  unfold potential kept
  rw [← integral_full cert.units]
  exact integral_mono _ _ _ _ _ (Nat.le_trans (Nat.mul_le_mul_right D.S enough)
    (Nat.le_add_right _ _))

end Classification.General.OrderedCharge
