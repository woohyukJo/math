import Classification.General.PreUnitRecordMarks

/-!
The single-cell estimate applies to any one of the first b-1
simple cells. To remove the matching leading digits, stop at the
first violation of the asserted upper bound.
-/
namespace Classification.General.PreUnitRecord
open PreTerminal Matched Projection

variable {b k L U q lo hi : Nat} {a p : Int} {allow : Int → Prop} {x : Nat → Nat}

theorem shift (hb : 2 ≤ b) (path : ExactPortion b a lo hi x)
    (start : q*b^k ≤ lo) (stop : hi ≤ b^(k+1))
    (above : ∀ t, lo ≤ t → t ≤ hi → q*b^k ≤ x t)
    (under : ∀ t, lo ≤ t → t < hi → x t < b^(k+1)) :
    ExactPortion b a (lo-q*b^k) (hi-q*b^k) (drop (q*b^k) (q*b^k) x) :=
  CutGap.translate (h:=k+1) (q:=q) hb (by omega) path start stop above under

namespace Stage
variable (h : Stage b a allow L U k)
include h

omit h in
theorem tinyEntry : b*(k+1) ≤ entry b L k := by
  have := fresh b L k
  have := Nat.mul_le_mul_left b (by omega : k+1 ≤ k+2)
  omega

theorem part : 128*b^(k-1) ≤ b^k := by
  have le := Nat.mul_le_mul_right (b^(k-1)) h.base
  rwa [← Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel h.unit] at le

theorem cell (hq : q+1 < b)
    (path : ExactPortion b a lo hi x) (ok : allow p) (tag : PortionPhase b a lo hi x p)
    (start : q*b^k ≤ lo) (ord : lo ≤ hi) (stop : hi ≤ (q+1)*b^k)
    (small : x lo ≤ q*b^k+b^(k-1)) :
    x hi ≤ (q+1)*b^k+entry b L k := by
  have big := h.part
  have tiny := h.short
  have top : (q+1)*b^k+b^k ≤ b^(k+1) := by
    rw [← Nat.succ_mul,Nat.pow_succ']
    exact Nat.mul_le_mul_right _ hq
  rw [Nat.succ_mul] at stop top ⊢
  apply Nat.le_of_not_gt
  intro hit
  obtain ⟨t,l,u,high,under⟩ := WidePrice.crossing ord
    (by omega : x lo < q*b^k+b^k+entry b L k+1) hit
  have part : BeforeTop b a (b^(k+1)) lo t x :=
    ⟨path.restrict (Nat.le_refl _) u,fun j lj uj => by have := under j lj uj; omega⟩
  obtain ⟨i,li,ui,init,above⟩ := part.excess_start h.hb (Nat.le_refl _)
    (Nat.le_of_lt l) (Nat.le_refl _) small
    (Nat.le_trans h.jump (Nat.le_trans tinyEntry tiny)) (by omega)
  have left := Nat.le_trans start li
  have seg := shift h.hb (part.portion.restrict li (Nat.le_refl _)) left
    (by omega) above (fun _ a b => part.below _ (Nat.le_trans li a) b)
  have phase := (tag.restrict li u).matched left (Nat.le_trans left ui) above
  have low : drop (q*b^k) (q*b^k) x (i-q*b^k) ≤ b^(k-1) := by
    rw [drop_eval _ _ left]
    omega
  have limit := h.single (Nat.sub_le_sub_right ui _) (by omega) low seg (h.phase ok q) phase
  rw [drop_eval _ _ (Nat.le_trans left ui)] at limit
  omega

theorem cap (hq : q < b) (path : ExactPortion b a lo hi x)
    (ok : allow p) (tag : PortionPhase b a lo hi x p)
    (ord : lo ≤ hi) (stop : hi ≤ q*b^k) (small : x lo ≤ b^(k-1)) :
    x hi ≤ q*b^k+b^(k-1) ∧ (1 ≤ q → x hi ≤ q*b^k+entry b L k) := by
  have big := h.part
  have tiny := h.short
  induction q generalizing hi with
  | zero =>
    rw [Nat.zero_mul] at stop
    rw [Nat.zero_mul,show hi=lo by omega]
    omega
  | succ q ih =>
    have lower (j : Nat) (lj : lo ≤ j) (uj : j ≤ hi) (late : j ≤ q*b^k) :=
      (ih (by omega) (path.restrict (Nat.le_refl _) uj)
        (tag.restrict (Nat.le_refl _) uj) lj late).1
    by_cases short : hi ≤ q*b^k
    · have := lower hi ord (Nat.le_refl _) short
      rw [Nat.succ_mul]
      omega
    let i := max lo (q*b^k)
    have l : lo ≤ i := Nat.le_max_left _ _
    have u : i ≤ hi := by unfold i; omega
    have atStart : x i ≤ q*b^k+b^(k-1) := by
      by_cases step : lo ≤ q*b^k
      · rw [show i=q*b^k by unfold i; omega]
        exact lower _ step (by omega) (Nat.le_refl _)
      rw [show i=lo by unfold i; omega]
      omega
    have := h.cell (show q+1 < b from hq) (path.restrict l (Nat.le_refl _)) ok
      (tag.restrict l (Nat.le_refl _)) (Nat.le_max_right _ _) u stop atStart
    change x hi ≤ (q+1)*b^k+b^(k-1) ∧ (1 ≤ q+1 → x hi ≤ (q+1)*b^k+entry b L k)
    omega

theorem past (hq : q < b)
    (path : ExactPortion b a lo hi x) (ok : allow p) (tag : PortionPhase b a lo hi x p)
    (small : x lo ≤ b^(k-1)) (ord : lo ≤ hi)
    (near : (q+1)*b^k ≤ x hi + gap b U (k+2)) : q*b^k < hi := by
  apply Nat.lt_of_not_ge
  intro short
  have := (h.cap hq path ok tag ord short small).1
  have := h.small
  have := h.part
  rw [Nat.succ_mul] at near
  omega

end Stage
end Classification.General.PreUnitRecord
