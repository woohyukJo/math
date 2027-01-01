import Classification.General.WordEval
import Classification.General.ExitLayout
import Classification.General.ExitDeficit

/-!
Local inequalities of the signed lower word. The variable v is a
deficit from the last point of a four-digit block, so v may exceed
the block length. Every congruence is modulo the digit modulus.
-/
namespace Classification.General.LowerWord
open PeakWord ExitEval

variable {D H w v t z q : Nat} {J : Job}

theorem raise_spec (pos : 0 < D) :
    H ≤ raiseTo D H v ∧ v ≤ raiseTo D H v ∧ raiseTo D H v % D = v%D := by
  unfold raiseTo
  split
  · exact ⟨by assumption,Nat.le_refl _,rfl⟩
  refine ⟨by omega,by omega,?_⟩
  have m := Nat.mod_lt (H-v) pos
  calc
    _ = (H+(D-(H-v)%D))%D := Nat.add_mod_mod _ _ _
    _ = ((v+(H-v)%D)+(D-(H-v)%D))%D := by
      rw [← Nat.mod_add_mod (v+_),Nat.add_mod_mod,Nat.add_sub_of_le (by omega : v ≤ H),
        Nat.mod_add_mod]
    _ = _ := by rw [Nat.add_assoc,Nat.add_sub_of_le (by omega),Nat.add_mod_right]

theorem base (mem : J ∈ roster) : 11 ≤ J.b := (of_decide_eq_true (shape_ok mem)).1

theorem setup (mem : J ∈ roster) :
    -(↑(J.b/4 : Nat) : Int) ≤ J.a ∧ J.a ≤ 2 ∧ 4 ≤ J.h ∧ J.h ≤ 16 ∧
    1 ≤ J.e ∧ J.e ≤ 3 ∧ 1 ≤ J.j ∧ J.j ≤ 2 ∧
    J.clearance + J.allowance < J.b^3 ∧ J.delay < J.b^3 := by
  have s := (of_decide_eq_true (shape_ok mem)).2.2.2.2.2.2.2.2.2.2.2
  exact ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,
    s.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.2.2.1⟩

theorem clearance (mem : J ∈ roster) :
    4*(J.b-1)+3 ≤ J.clearance ∧ J.clearance ≤ J.b^4 := by
  have hb := base mem
  have u := setup mem
  have cap := Nat.pow_le_pow_right (by omega : 0 < J.b) (by decide : 3 ≤ 4)
  have mul := Nat.mul_le_mul_right (J.b-1) u.2.2.1
  constructor
  · unfold Job.clearance; omega
  omega

theorem residue (same : w%D = v%D) : (D:Int) ∣ (w:Int)-v := by
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,same]

/-- The next deficit may be rounded up in the same progression. -/
structure Step (J : Job) (t v z : Nat) : Prop where
  live : t < J.b^4
  small : v < J.b^5
  cap : J.clearance ≤ v+1
  lead : J.b^4 ≤ t+J.allowance+v+1
  wait : t ≤ J.delay → J.b^4 ≤ v+1
  price : ∀ w ≤ v, w%(J.b-1) = v%(J.b-1) →
    (w:Int)+digits J.b w ≤ z+J.a+digits J.b (J.b^4-1-t)
  progression : (↑(J.b-1 : Nat) : Int) ∣
    (z:Int)+J.a+digits J.b (J.b^4-1-t)-2*v

theorem Step.weaken (old : Step J t v z) (le : z ≤ q) (same : q%(J.b-1)=z%(J.b-1)) :
    Step J t v q := by
  refine ⟨old.live,old.small,old.cap,old.lead,old.wait,?_,?_⟩
  · intro w low equal
    have := old.price w low equal
    omega
  rw [show (q:Int)+J.a+digits J.b (J.b^4-1-t)-2*v =
    ((z:Int)+J.a+digits J.b (J.b^4-1-t)-2*v) + (q-z) by omega]
  exact Int.dvd_add old.progression (residue same)

theorem make_step (mem : J ∈ roster) (live : t < J.b^4)
    (low : gate J.b J.clearance J.allowance J.delay t ≤ v) (small : v < J.b^5) :
    Step J t v (next J.b J.a t v) := by
  have hb := base mem
  have hb2 : 2 ≤ J.b := by omega
  have room := clearance mem
  have cap : J.clearance ≤ v+1 ∧ J.b^4 ≤ t+J.allowance+v+1 ∧
      (t ≤ J.delay → J.b^4 ≤ v+1) := by
    unfold gate at low
    split at low <;> omega
  have bound := digits_power_bound hb2 (by omega : J.b^4-1-t < J.b^4)
  have price := (setup mem).2.1
  have env := fast5_envelope hb (Nat.le_refl _)
  have full := env.dominates small (Nat.le_refl _) rfl
  have eq : (next J.b J.a t v : Int) + J.a + digits J.b (J.b^4-1-t) =
      ↑(fast5 J.b v) := by
    rw [next,sum4_eq hb2 (by omega)]
    omega
  refine ⟨live,small,cap.1,cap.2.1,cap.2.2,?_,?_⟩
  · intro w le mod
    rw [eq,← Int.ofNat_add]
    exact Int.ofNat_le.mpr (env.dominates small le mod)
  rw [eq]
  exact max_dvd hb small

end Classification.General.LowerWord
