import Classification.General.WordPivot
import Classification.General.RecoverLaw

/-!
A loss has the full size of a digit modulus. The resulting pivot
has order at least h+2 and is in the certified recovery range. Even
if the translated position is already past the final target while
the true position is still below it, this cannot cause a loss.
-/
namespace Classification.General.LowerWord
open ExitEval

variable {J : Job} {b k W U t i h s η : Nat} {x y X Y p : Int}

theorem enough_order (mem : J ∈ roster)
    (gap : (↑J.clearance:Int)+↑(J.b-1 : Nat)+J.a+1 ≤ ↑((J.b-1)*k : Nat)) :
    J.h+2 ≤ k := by
  have hb := base mem
  have low := (setup mem).1
  apply Nat.le_of_not_gt
  intro small
  have order := Nat.mul_le_mul_left (J.b-1) (by omega : k ≤ J.h+1)
  rw [Nat.mul_succ,Nat.mul_comm (J.b-1) J.h] at order
  unfold Job.clearance at gap
  omega

theorem near_top (hb : 2 ≤ b) {A : Int} (pos : 0 ≤ x) (small : x < ↑(b^h : Nat))
    (early : t < b^h) (near : ↑(b^h : Nat) ≤ x+η) (shift : η < b)
    (move : y = Chart.positive b (A+η) t x.toNat) :
    (↑(b^h : Nat) : Int)+A+1 ≤ y+η := by
  have price := digits_complement hb h x.toNat (by omega)
  rw [digits_small hb (b^h-1-x.toNat) (by omega)] at price
  have cap := digits_power_bound hb early
  unfold Chart.positive at move
  omega

theorem next_pivot (mem : J ∈ roster) (deep : 4 ≤ h) (time : t < J.b^h)
    (shift : η < J.b) (pos : 0 ≤ x) (small : x < ↑(J.b^h : Nat))
    (move : y = Chart.positive J.b (J.a+η) t x.toNat)
    (div : J.b^4 ∣ U) (lo : U ≤ t) (lt : t < U+J.b^4)
    (ahead : ↑(U+J.b^4 : Nat) ≤ x+η)
    (cap : Y+↑J.clearance ≤ ↑(U+J.b^4 : Nat))
    (clock : Y ≤ (t:Int)+1+J.allowance)
    (lost : y+η+↑(J.b-1 : Nat) ≤ Y) :
    ∃ k W, J.h+2 ≤ k ∧ J.b^k ∣ W ∧ ¬J.b^(k+1) ∣ W ∧
      t < W ∧ W ≤ t+((J.b-1)*k+J.allowance) ∧
      (W:Int) ≤ x+η ∧ x+η < (W:Int)+↑(J.b^k : Nat) ∧ y+η < W ∧ W+J.delay+J.b^3 < J.b^h := by
  have hb := base mem
  have hb2 : 2 ≤ J.b := by omega
  have low := (setup mem).1
  have translated : x+η < ↑(J.b^h : Nat) := by
    apply Int.lt_of_not_ge
    intro full
    have bound := near_top hb2 pos small time full shift move
    have space := Nat.le_of_dvd (by omega : 0 < J.b^h-U)
      (Nat.dvd_sub (Nat.pow_dvd_pow J.b deep) div)
    omega
  let z := x.toNat+η
  have zh : z < J.b^h := by unfold z; omega
  obtain ⟨k,W,lk,uk,dvd,exactK,reach,above,close,price⟩ :=
    pivot_exists hb2 deep div lo lt (by unfold z; omega : U+J.b^4 ≤ z) zh
  have paid := PeakWord.digit_translate hb2 x.toNat η
  have debit : (W:Int)+1+J.a ≤ y+η+↑((J.b-1)*k : Nat) := by
    unfold z at *
    unfold Chart.positive at move
    omega
  have threshold := enough_order (k:=k) mem (by omega)
  have more := Nat.le_of_dvd (by omega : 0 < J.b^h-W)
    (Nat.dvd_sub (Nat.pow_dvd_pow J.b (Nat.le_of_lt uk)) dvd)
  have slot := Nat.pow_le_pow_right (by omega : 0 < J.b) lk
  have wide : 2*J.b^3 < J.b^4 := by
    rw [← width J]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  have short := (setup mem).2.2.2.2.2.2.2.2.2
  unfold z at above close
  exact ⟨k,W,threshold,dvd,exactK,by omega,by omega,by omega,by omega,by omega,by omega⟩

end Classification.General.LowerWord
