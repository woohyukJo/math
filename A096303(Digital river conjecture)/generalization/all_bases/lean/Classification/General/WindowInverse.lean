import Classification.General.WindowLaw
import Classification.General.RelativeLaw

/-!
An inverse on a single time window after diagonal extraction.
Its ratio of masses is rational, and its values at every terminating
interior level are terminating. Limits are expressed by integer meshes.
-/

namespace Classification.General.RecordWindow

open Mass TerminatingLimit LevelPair

variable {b M P Q D V t H n i : Nat} {A : Int} {z : Weight}
  (R : RecordWindow b A z M P Q D V t)

def coreStart := cumulative z b R.H R.u - R.value R.start

theorem mass_at_grid (hi : i < b^n) (hn : n ≤ H) (hk : H ≤ R.k) :
    (geom z b)^H * R.levelMassAt n i = (geom z b)^H * R.coreStart +
      R.spatialMass * cumulative z b H (lift b H n i) := by
  have pos : 0 < b := by have := R.base; omega
  have cut := Nat.mul_le_mul_right (b^(R.k-n)) (Nat.le_of_lt hi)
  rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_trans hn hk)] at cut
  have lower := cumulative_mono R.weight pos R.start_le
    (by have := R.full; omega : R.u ≤ b^R.H)
  have upper := cumulative_mono R.weight pos (Nat.le_add_right R.u (i*b^(R.k-n)))
    (Nat.le_trans (Nat.add_le_add_left cut _) R.full)
  have start : R.levelMassAt n i = R.coreStart + Rigidity.inc z b R.H R.u (i*b^(R.k-n)) := by
    unfold levelMassAt coreStart value point Rigidity.inc
    omega
  rw [start, Nat.mul_add]
  apply congrArg ((geom z b)^H * R.coreStart + ·)
  have hi' := lift_le (Nat.le_trans hn hk) (Nat.le_of_lt hi)
  have profile := Rigidity.inc_profile R.base2 R.weight
    R.focus.core.fits.aligned R.full hi'
  have liftmass := cumulative_lift R.base2 z hk (lift_le hn (Nat.le_of_lt hi))
  rw [lift_lift hn hk] at liftmass
  rw [liftmass] at profile
  apply Nat.mul_right_cancel (Nat.pow_pos (geom_pos R.weight pos) :
    0 < (geom z b)^(R.k-H))
  rw [Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_of_le hk,
    Nat.mul_comm ((geom z b)^R.k), Nat.mul_assoc R.spatialMass]
  exact profile

variable {σ : Nat → Nat} (S : ∀ t, RecordWindow b A z M P Q D V (σ t))

theorem mass_difference (seq : Increasing σ) :
    RelativeLaw.Differences b z (fun t => (S t).spatialMass)
      (fun n i t => (S t).levelMassAt n i) := by
  intro n i m j hi hj small _ H large
  refine ⟨H,?_⟩
  intro t ht
  have hk := Nat.le_trans ht (Nat.le_trans (seq.index t) (S t).focus.depth)
  rw [Nat.mul_sub_left_distrib,(S t).mass_at_grid hj.2 large hk,
    (S t).mass_at_grid hi.2 (Nat.le_trans small large) hk,Nat.mul_sub_left_distrib]
  rw [Nat.add_sub_add_left]

theorem ratio {d p : Nat → Nat → Nat} {C : Nat} (seq : Increasing σ)
    (inv : Inverse b C d p)
    (limits : ∀ n i, Interior b n i → Converges b
      (fun t => (S t).h) (fun t => (S t).passage n i) (d n i) (p n i)) :
    ∃ a c, 0 < a ∧ 0 < c ∧ Proportional b z a c d p ∧
      GridContinuity.Vanishing (fun t => (S t).spatialMass)
        (fun t => a*(S t).spatialMass) (fun t => c*(S t).gain) := by
  refine RelativeLaw.proportional (S 0).base2 (S 0).weight inv
    ⟨0,fun t _ => AlignedPrice.increment_pos (S t).base2 (S t).weight (S t).full⟩
    ?_ (mass_difference S seq)
  exact fun n i hi => law_at_level seq S hi.2 (inv.range _ _ hi) (limits n i hi)

end Classification.General.RecordWindow
