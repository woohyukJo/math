import Classification.General.WideTrack
import Classification.General.WordPivot
import Classification.General.WideHalf

/-! The one-unit lift has a rigid first-loss condition.
The input and the output both lie in progressions modulo b-1.
The two progression gaps force the carry order to be at least b+4. -/
namespace Classification.General.WideTrack
open ExitEval PeakWord

variable {b t z : Nat} {A p x y X : Int} {U : Nat → Int}

theorem gap_one (ref : Chart.Normal b (A-1) ⟨t,X⟩ p)
    (actual : Chart.Normal b A ⟨t,x⟩ p) :
    (↑(b-1 : Nat) : Int) ∣ x+1-X := by
  have eq : Chart.Normal b (A-1+↑(1:Nat)) ⟨t,x⟩ p := by
    rw [show A-1+↑(1:Nat) = A by omega]
    exact actual
  exact LowerWord.phase_diff eq ref

theorem modulus_gap {u : Int} (pos : 0 < u)
    (div : (↑(b-1 : Nat) : Int) ∣ u) : ↑(b-1 : Nat) ≤ u := by
  obtain ⟨q,eq⟩ := div
  have ge : 1 ≤ q := by
    by_cases low : q ≤ 0
    · have := Int.mul_le_mul_of_nonneg_left low (by omega : 0 ≤ (↑(b-1 : Nat) : Int))
      rw [Int.mul_zero] at this
      omega
    omega
  have := Int.mul_le_mul_of_nonneg_left ge (by omega : 0 ≤ (↑(b-1 : Nat) : Int))
  rw [Int.mul_one] at this
  omega

theorem square_mod (hb : 2 ≤ b) :
    (↑(b-1 : Nat) : Int) ∣ 1-↑(b^2 : Nat) := by
  have h := digit_dvd hb (b^2)
  rwa [WidePrice.digit_one hb] at h

theorem at_most (hb : 11 ≤ b) (le : z ≤ b^2)
    (classEq : z%(b-1)=(b^2)%(b-1)) : z+digits b z ≤ b^2+1 := by
  have base : 2 ≤ b := by omega
  have lt : b^2 < b^3 := by
    have := WidePrice.double_lt (by omega : 3 ≤ b) 2
    change 2*b^2 < b^3 at this
    omega
  have top := Nat.lt_of_lt_of_le lt
    (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 3 ≤ 4))
  have h := (fast4_envelope hb).dominates top le classEq
  rw [fast4_eq base top,progressionMax,if_neg (by omega)] at h
  simpa only [WidePrice.digit_one base] using h

theorem keep (hb : 11 ≤ b) (w : Good b A p U) (actual : Chart.Normal b A ⟨t,x⟩ p)
    (pos : 0 ≤ x) (le : x ≤ U t) (close : U t ≤ x+↑(b^2 : Nat))
    (step : y = Chart.positive b A t x.toNat) : U (t+1) ≤ y+↑(b^2 : Nat) := by
  have base : 2 ≤ b := by omega
  let d := (U t-x).toNat
  have eq : (d:Int) = U t-x := Int.toNat_of_nonneg (by omega)
  have same : d%(b-1)=b^2%(b-1) := by
    apply Int.ofNat_inj.mp
    rw [Int.ofNat_emod,Int.ofNat_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have h := Int.dvd_sub (square_mod base) (gap_one (w.phase t) actual)
    rw [show (d:Int)-↑(b^2 : Nat) = (1-↑(b^2 : Nat))-(x+1-U t) by omega]
    exact Int.emod_eq_zero_of_dvd h
  have top := at_most hb (by omega : d ≤ b^2) same
  have bound := digits_add_le b x.toNat d
  rw [show x.toNat+d=(U t).toNat by omega] at bound
  have ord := w.move t (by omega)
  unfold Chart.positive at ord step
  omega

theorem output_gap (hb : 11 ≤ b) (w : Good b A p U)
    (actual : Chart.Normal b A ⟨t,x⟩ p) (pos : 0 ≤ x)
    (step : y = Chart.positive b A t x.toNat) (fail : y+↑(b^2 : Nat) < U (t+1)) :
    y+↑(b^2 : Nat)+↑(b-1 : Nat) ≤ U (t+1) := by
  have base : 2 ≤ b := by omega
  have actual' := LowerWord.positive_next base actual pos step
  have h := Int.dvd_sub (square_mod base) (gap_one (w.phase (t+1)) actual')
  have rise := modulus_gap (by omega : 0 <
    (1-↑(b^2 : Nat) : Int)-(y+1-U (t+1))) h
  omega

end Classification.General.WideTrack
