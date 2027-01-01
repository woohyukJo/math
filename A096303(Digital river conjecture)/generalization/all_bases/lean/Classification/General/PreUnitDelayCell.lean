import Classification.General.PreUnitDelayGuard
import Classification.General.WideStep

/-!
A hit of T=b^(k+1) is late enough to remove several small clock
cells. On the final stretch above T the coefficient is below the
linear peak floor. The output of the segment may be a first hit
of the outer boundary.
-/
namespace Classification.General.PreUnitDelay
open Matched WidePrice DigitBand

variable {b k q u v w lo hi L E : Nat} {A d p : Int} {allow : Int → Prop}
  {x : Nat → Nat}

theorem top_digit (hb : 2 ≤ b) (hq : q < b) {t : Nat}
    (low : q*b^u ≤ t) (high : t < b^(u+1)) :
    digits b t = digits b (q*b^u) + digits b (t-q*b^u) := by
  have eq := digits_top (h:=u+1) (q:=q) (t:=t-q*b^u) hb (by omega)
    (by rw [Nat.add_sub_cancel,Nat.add_sub_of_le low]; exact high)
  rw [Nat.add_sub_cancel,Nat.add_sub_of_le low] at eq
  rwa [digits_shift hb,digits_small hb _ hq]

/-- The clock and space prefixes can have different lengths. -/
theorem excess (hb : 2 ≤ b) (hq : q < b)
    (seg : BeforeTop b A (b^(v+1)) lo hi x) (tag : PortionPhase b A lo hi x p)
    (start : q*b^u ≤ lo) (order : lo ≤ hi) (stop : hi ≤ b^(u+1))
    (above : ∀ t, lo ≤ t → t ≤ hi → b^v ≤ x t) :
    ExactPortion b (A+1-q) (lo-q*b^u) (hi-q*b^u) (drop (q*b^u) (b^v) x) ∧
    PortionPhase b (A+1-q) (lo-q*b^u) (hi-q*b^u) (drop (q*b^u) (b^v) x)
      ((2:Int)^(q*b^u)*p) := by
  have H := strip hb seg.portion tag start (Nat.le_trans start order) above
    (fun _ l h => top_digit hb hq (by omega) (by omega))
    (fun t l h => digits_low hb (above t l (Nat.le_of_lt h)) (seg.below _ l h))
  rw [coefficient,digit_one hb,digits_shift hb,digits_small hb _ hq,Int.ofNat_one] at H
  exact H

theorem late (first : Excludes b A allow 0 w w E k)
    (seg : ExactPortion b A lo hi x) (ok : allow p) (phase : PortionPhase b A lo hi x p)
    (order : lo ≤ hi) (stop : hi ≤ b^(k+1)) (init : x lo ≤ w*b^k+E*(k+1))
    (small : x lo < b^(k+1)) (hit : b^(k+1) ≤ x hi) : w*b^k < hi := by
  obtain ⟨s,ls,sh,above,under⟩ := crossing order small hit
  have firstHit : PortionHit b A (b^(k+1)) lo s x (b^(k+1)-s) (x s-b^(k+1)) :=
    ⟨ls,seg.restrict (Nat.le_refl _) sh,under,by omega,by omega⟩
  exact Nat.lt_of_not_ge fun early => first firstHit ok
    (phase.restrict (Nat.le_refl _) sh) (by simp) (by omega) init

theorem jump (hb : 2 ≤ b) (large : A.toNat ≤ k+2) :
    (b-1)*(k+2)+A.toNat ≤ b*(k+2) := by
  have := Nat.succ_mul (b-1) (k+2)
  rw [show (b-1).succ=b by omega] at this
  omega

theorem cell (hb : 2 ≤ b) (hw : w < b) (cheap : A+1-w ≤ d-1)
    (large : A.toNat ≤ k+2) (first : Excludes b A allow 0 w w E k)
    (rot : Rotates (b^k) allow) (peak : LinearPeak b d L allow)
    (seg : BeforeTop b A (b^(k+2)) lo hi x) (ok : allow p)
    (phase : PortionPhase b A lo hi x p) (order : lo ≤ hi)
    (stop : hi ≤ b^(k+1)) (init : x lo ≤ w*b^k+E*(k+1)) (small : x lo < b^(k+1)) :
    x hi ≤ b^(k+1)+L*(b*(k+2)+1) := by
  by_cases hit : b^(k+1) ≤ x hi
  · obtain ⟨i,l,u,bound,above⟩ := seg.excess_start hb (Nat.le_refl _) order
      (Nat.le_refl hi) (by omega : x lo ≤ b^(k+1)+b*(k+2)) (jump hb large) hit
    have later := late first (seg.portion.restrict (Nat.le_refl _) u) ok
      (phase.restrict (Nat.le_refl _) u) l (by omega) init small (above i (Nat.le_refl _) u)
    have cut : BeforeTop b A (b^(k+2)) i hi x :=
      ⟨seg.portion.restrict l (Nat.le_refl _),fun t lt ht => seg.below t (by omega) ht⟩
    obtain ⟨path,tag⟩ := excess hb hw cut (phase.restrict l (Nat.le_refl _))
      (Nat.le_of_lt later) u stop above
    have limit := peak cheap (Nat.sub_le_sub_right u _) path (rot _ (Nat.dvd_mul_left _ _) p ok) tag
    rw [drop_eval _ _ (Nat.le_trans (Nat.le_of_lt later) u),
      drop_eval _ _ (Nat.le_of_lt later)] at limit
    have := Nat.mul_le_mul_left L (by omega : x i-b^(k+1)+1 ≤ b*(k+2)+1)
    omega
  omega

theorem half (hb : 2 ≤ b) (hw : w < b) (cheap : A-w ≤ d-1)
    (large : A.toNat ≤ k+2) (first : Excludes b (A-1) allow 0 w w 0 k)
    (rot : Rotates (b^k) allow) (peak : LinearPeak b d L allow)
    (seg : BeforeTop b A (b^(k+2)) lo hi x) (ok : allow p)
    (phase : PortionPhase b A lo hi x p)
    (start : b^(k+1) ≤ lo) (order : lo ≤ hi) (stop : hi ≤ 2*b^(k+1))
    (init : x lo ≤ w*b^k) : x hi ≤ b^(k+1)+L*(b*(k+2)+1) := by
  let T := b^(k+1)
  have ht : T ≤ hi := Nat.le_trans start order
  obtain ⟨path,tag⟩ := strip (T:=T) (Y:=0) hb
    seg.portion phase start ht (fun _ _ _ => Nat.zero_le _)
    (fun t lt ut => digits_remove hb (Nat.dvd_refl (b^(k+1))) (by omega) (by omega))
    (fun t _ _ => by simp [digits_zero])
  have coeff : coefficient b A T 0 = A-1 := by
    unfold T
    rw [coefficient,digit_one hb,digits_zero]; omega
  rw [coeff] at path tag
  have bound : BeforeTop b (A-1) (b^(k+2)) (lo-T) (hi-T) (drop T 0 x) := by
    refine ⟨path,?_⟩
    intro t lt ut
    rw [drop,Nat.sub_zero]
    exact seg.below _ (by omega) (by omega)
  have small : drop T 0 x (lo-T) ≤ w*b^k := by
    rw [drop_eval _ _ start,Nat.sub_zero]
    exact init
  have low : w*b^k < b^(k+1) := by
    rw [Nat.pow_succ']; exact Nat.mul_lt_mul_of_pos_right hw (Nat.pow_pos (by omega))
  have est := cell hb hw (by omega : A-1+1-w ≤ d-1) (by omega) first rot peak bound
    (rot T (by unfold T; rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _) _ ok)
    tag (by omega) (by unfold T; omega) (by omega) (by omega)
  rwa [drop_eval _ _ ht,Nat.sub_zero] at est

end Classification.General.PreUnitDelay
