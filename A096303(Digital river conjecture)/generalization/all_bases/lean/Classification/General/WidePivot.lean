import Classification.General.WideLoss
import Classification.General.WideRecoverLaw
import Classification.General.WideRecoverPlace

/-!
During a loss the true height lies strictly above the witness.
The leading differing digit gives s(U)+1 ≤ s(x)+Dk. The residue
spacing on each side of the failed step then forces k ≥ b+4.
-/
namespace Classification.General.WideTrack

variable {b t h k Y : Nat} {A p x y : Int} {U : Nat → Int}

theorem loss_position (hb : 128 ≤ b) (cost : -(↑(b/4 : Nat) : Int) ≤ A)
    (w : Good b A p U)
    (step : y = Chart.positive b A t x.toNat)
    (lost : y+↑(b^2 : Nat) < U (t+1)) : 0 ≤ U t := by
  apply Int.le_of_not_gt
  intro low
  have move := w.gain t
  have near := w.lower t
  have space : 9*b^2 ≤ b^3 := by
    rw [Nat.pow_succ' (n:=2)]
    exact Nat.mul_le_mul_right _ (by omega)
  have cap := digits_power_bound (by omega : 2 ≤ b) (by omega : t < b^3)
  have room := Nat.mul_le_mul_right b hb
  rw [← Nat.pow_two] at room
  unfold Chart.positive at step
  omega

theorem large_order (hb : 128 ≤ b)
    (need : b^2+2*(b-1)+1 ≤ (b-1)*k) : b+4 ≤ k := by
  apply Nat.le_of_not_gt
  intro small
  have h := Nat.mul_le_mul_left (b-1) (by omega : k ≤ b+3)
  have le := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 2)
  rw [Nat.pow_one] at le
  rw [Nat.mul_add,Nat.sub_mul b 1 b,Nat.one_mul,← Nat.pow_two] at h
  omega

theorem lost_pivot (hb : 128 ≤ b) (cost : -(↑(b/4 : Nat) : Int) ≤ A)
    (w : Good b A p U) (actual : Chart.Normal b A ⟨t,x⟩ p)
    (pos : 0 ≤ x) (le : U t ≤ x+↑(b^2 : Nat))
    (step : y = Chart.positive b A t x.toNat)
    (lost : y+↑(b^2 : Nat) < U (t+1))
    (deep : 4 ≤ h) (below : x < ↑(b^h : Nat)) :
    ∃ k Y, b+4 ≤ k ∧ k < h ∧ b^k ∣ Y ∧ ¬ b^(k+1) ∣ Y ∧ t < Y ∧
      Y ≤ t+(b-1)*k ∧ (Y:Int) ≤ x ∧ x < (Y:Int)+↑(b^k : Nat) ∧ y < Y := by
  have base : 2 ≤ b := by omega
  have positive : 0 < b^4 := Nat.pow_pos (by omega)
  have nonneg := loss_position hb cost w step lost
  have prior : U t < x := by
    apply Int.lt_of_not_ge
    intro back
    have := keep (by omega) w actual pos back le step
    omega
  have gap := modulus_gap (by omega : 0 < x+1-U t) (gap_one (w.phase t) actual)
  have other := output_gap (by omega) w actual pos step lost
  have action := w.move t nonneg
  let q := (U t).toNat/b^4
  let B := b^4*q
  have room : B ≤ (U t).toNat := Nat.mul_div_le _ _
  have cap : (U t).toNat < B+b^4 := by
    have h := Nat.div_add_mod (U t).toNat (b^4)
    have := Nat.mod_lt (U t).toNat positive
    unfold B q
    omega
  have escaped : B+b^4 ≤ x.toNat := by
    apply Nat.le_of_not_gt
    intro inside
    have left := Matched.digits_remove base (Nat.dvd_mul_right (b^4) q) room cap
    have right := Matched.digits_remove base (Nat.dvd_mul_right (b^4) q)
      (by omega : B ≤ x.toNat) inside
    have small := digits_power_bound base (by omega : (U t).toNat-B < b^4)
    change digits b (U t).toNat = digits b B+digits b ((U t).toNat-B) at left
    change digits b x.toNat = digits b B+digits b (x.toNat-B) at right
    have ample := Nat.mul_le_mul_right b hb
    rw [← Nat.pow_two] at ample
    unfold Chart.positive at action step
    omega
  obtain ⟨k,W,_,uk,align,exactK,lo,up,near,price⟩ :=
    LowerWord.pivot_exists base deep (Nat.dvd_mul_right (b^4) q) room cap escaped
      (by omega : x.toNat < b^h)
  have dist : (W:Int) ≤ U t+↑((b-1)*k : Nat)-↑(b^2 : Nat) := by
    unfold Chart.positive at action step
    omega
  have high : b+4 ≤ k := by
    apply large_order hb
    unfold Chart.positive at action step
    omega
  have atW : (W:Int) ≤ x := by omega
  have fit : x < (W:Int)+↑(b^k : Nat) := by omega
  have before : U t < (W:Int) := by omega
  obtain ⟨past,atMost,down⟩ := WideRecover.place hb cost high (by omega) align
    atW fit before (w.upper t) (w.lower t) (w.gain t) step lost dist
  exact ⟨k,W,high,uk,align,exactK,past,atMost,atW,fit,down⟩

end Classification.General.WideTrack
