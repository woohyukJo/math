import Classification.General.WideStay
import Classification.General.WideRecover

/-!
At the last six two-digit cells the clock prefix is a multiple of
b². The apparent discrepancy between the two prices is exactly one
modulo b-1, so the same deficit test as for the signed words applies.
The threshold for large starts depends only on b.
-/
namespace Classification.General.WideTrack
open ExitEval

variable {b h s t I : Nat} {p A : Int} {U x : Nat → Int} {allow : Int → Prop}

theorem terminal (hb : 128 ≤ b) (deep : 6 ≤ h)
    (w : Good b A p U) (cut : s+6*b^2=b^h) (order : t ≤ s)
    (miss : Miss b A (b^h) t x)
    (actual : Chart.Normal b A ⟨t,x t⟩ p)
    (positive : ∀ j, t ≤ j → j ≤ s → 0 ≤ x j)
    (tracked : U s ≤ x s+↑(b^2 : Nat)) : False := by
  have base : 2 ≤ b := by omega
  have aligned : b^2 ∣ s := by
    have div := Nat.pow_dvd_pow b (by omega : 2 ≤ h)
    rw [← cut] at div
    have := Nat.dvd_sub div (Nat.dvd_mul_left _ 6)
    rwa [Nat.add_sub_cancel] at this
  have len : 6*b^2 ≤ b^4 := by
    have square : 6 ≤ b^2 := by
      rw [Nat.pow_two]
      have := Nat.mul_le_mul hb hb
      omega
    rw [show (4:Nat)=2+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ square
  have eq : (endDebt b s (U s) : Int) = (↑(b^h : Nat) : Int)-1-U s+↑(b^2 : Nat) := by
    have := w.upper s
    unfold endDebt
    omega
  have nonneg := miss.1 s order (by omega)
  have real : (debt (b^h) (x s) : Int) = (↑(b^h : Nat) : Int)-1-x s := by unfold debt; omega
  have upper : debt (b^h) (x s) ≤ endDebt b s (U s)+0 := by omega
  have matchPhase : Aligned b 0 (debt (b^h) (x s)) (endDebt b s (U s)) := by
    have norm := phase_at base miss order (by omega) positive actual
    have div := Int.dvd_sub (square_mod base) (gap_one (w.phase s) norm)
    unfold Aligned
    rw [show ((debt (b^h) (x s):Int)-↑(0:Nat)-endDebt b s (U s)) =
      (1-↑(b^2 : Nat) : Int)-(x s+1-U s) by omega]
    exact div
  have sub : Miss b (A+↑(0:Nat)) (b^h) s x := by
    rw [Int.ofNat_zero,Int.add_zero]
    exact ⟨fun j l u => miss.1 j (by omega) u,fun j l u => miss.2 j (by omega) u⟩
  exact impossible (by omega) deep (by omega : 0 < b) len cut sub
    (w.finish s aligned) upper matchPhase

def buffer (b : Nat) := clock b*(clock b+b)+clock b+b^2

theorem initial (hb : 128 ≤ b) (cost : -(↑(b/4:Nat):Int) ≤ A)
    (miss : Miss b A (b^h) t x) (time : clock b ≤ b^h)
    (large : buffer b ≤ x t) :
    ∀ j, t ≤ j → j < clock b → 0 ≤ x j := by
  let L := clock b
  have base : 2 ≤ b := by omega
  have big : (↑(L*(L+b) : Nat) : Int) ≤ x t := by unfold buffer at large; unfold L; omega
  have bound (j : Nat) (l : t ≤ j) (u : j ≤ L) :
      (↑((L-j)*(L+b) : Nat) : Int) ≤ x j := by
    induction j with
    | zero => rw [Nat.sub_zero,show 0=t by omega]; exact big
    | succ j ih =>
      by_cases first : j+1=t
      · have := Nat.mul_le_mul_right (L+b) (Nat.sub_le L (j+1))
        rw [← first] at big
        omega
      have prev := ih (by omega) (by omega)
      have step := miss.2 j (by omega) (by change L ≤ _ at time; omega) (by omega)
      have price := PeakWord.digit_translate base 0 j
      rw [Nat.zero_add,digits_zero] at price
      have eq : (L-j)*(L+b) = (L-(j+1))*(L+b)+(L+b) := by
        rw [← Nat.succ_mul,show (L-(j+1)).succ=L-j by omega]
      unfold Chart.positive at step
      omega
  intro j l u
  have := bound j l (Nat.le_of_lt u)
  omega

theorem early (hb : 128 ≤ b) (cost : -(↑(b/4:Nat):Int) ≤ A) (cap : A ≤ b)
    (data : ∀ p, allow p → ∃ U, Good b A p U) : Launch.Early b A allow := by
  have square : b ≤ b^2 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 2)
  have size : 2 ≤ clock b := by unfold clock; omega
  refine ⟨clock b,buffer b,clock b+6*b^2+6,size,?_⟩
  rintro h deep t f time pos start ⟨p,ok,norm⟩ below steps
  obtain ⟨w,proof⟩ := data p ok
  have amount := pow_grows (by omega : 2 ≤ b) h
  let s := b^h-6*b^2
  have cut : s+6*b^2=b^h := Nat.sub_add_cancel (by omega)
  have miss : Miss b A (b^h) t f := ⟨below,steps⟩
  by_cases neg : ∃ j, t ≤ j ∧ j+1 < clock b ∧ 0 ≤ f j ∧ f (j+1) < 0
  · refine ⟨?_,neg⟩
    apply Int.lt_of_not_ge
    intro big
    obtain ⟨j,l,u,_,fail⟩ := neg
    have := initial hb cost miss (by omega) big (j+1) (by omega) u
    omega
  have first (j : Nat) (l : t ≤ j) (u : j < clock b) : 0 ≤ f j := by
    induction j with
    | zero => rwa [show 0=t by omega]
    | succ j ih =>
      by_cases eq : j+1=t
      · rwa [eq]
      exact Int.le_of_not_gt fun low =>
        neg ⟨j,by omega,u,ih (by omega) (by omega),low⟩
  have attach : w t ≤ f t+↑(b^2 : Nat) := by
    have := proof.upper t
    unfold buffer at start
    omega
  obtain ⟨live,finalBound⟩ := keep_to_cut hb cost (WideRecover.recover hb cost cap) proof
    (by omega) cut miss (by omega) norm pos attach first
  exact (terminal hb (by omega) proof cut (by omega) miss norm live finalBound).elim

end Classification.General.WideTrack
