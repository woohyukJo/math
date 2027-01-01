import Classification.General.PreShortRoom

/-! A reset in the last 22 percent of the word. Remove one leading
clock digit and one leading spatial digit. The resulting price is below
the peak threshold, even if the excess first appears much later. -/
namespace Classification.General.PreShort

open Matched

def row02 (b : Nat) := (b+49)/50

variable {b l g q L K s t T Y : Nat} {allow : Int → Prop} {x : Nat → Nat} {d : Int}

theorem top_digit (hb : 2 ≤ b) (hl : 1 ≤ l) (left : q < b)
    (start : q*b^(l-1) ≤ t) (last : t < b^l) :
    digits b t = digits b (q*b^(l-1)) + digits b (t-q*b^(l-1)) := by
  have h := digits_top (q := q) hb hl (t := t-q*b^(l-1))
    (by rw [Nat.add_sub_of_le start]; exact last)
  rw [Nat.add_sub_of_le start] at h
  rw [digits_shift hb,digits_small hb _ left]
  exact h

theorem Room.units (room : Room b l K) : b*b^(l-1) = b^l := by
  have := room.long
  rw [← Nat.pow_succ',show (l-1).succ=l by omega]

theorem Room.cut (room : Room b l K) (window : Window b l L) :
    L ≤ row02 b*b^(l-1) ∧
    100*(row02 b*b^(l-1)+K*(2*bill b l+1)) ≤ 3*b^l := by
  have hb := room.base
  have fee := room.entry
  rw [Nat.succ_mul (n := K)] at fee
  have low := Nat.mul_le_mul_right (b^(l-1)) (by unfold row02; omega : b ≤ 50*row02 b)
  have high := Nat.mul_le_mul_right (b^(l-1))
    (by unfold row02; omega : 100*row02 b ≤ 2*b+98)
  have large := Nat.mul_le_mul_right (b^(l-1)) hb
  rw [room.units,Nat.mul_assoc] at low
  rw [Nat.add_mul,Nat.mul_assoc 2,room.units,Nat.mul_assoc 100] at high
  rw [room.units] at large
  have := window.2
  omega

theorem Input.late (src : Input b g K d allow) (room : Room b l K)
    (word : Word b l g q L allow x) (window : Window b l L) (hq : q ≤ 7)
    (time : clock78 b*b^(l-1) ≤ s) (hs : s ≤ b^l)
    (init : x s ≤ L+2*bill b l) :
    100*x (b^l) ≤ 3*b^l := by
  have hb := src.base
  have hb' : 2 ≤ b := by omega
  have big := room.long
  have size := room.space
  have cap := room.budget
  have bill' := room.growth src.high (by omega : q ≤ 9)
  obtain ⟨le,fee⟩ := room.cut window
  let Y := row02 b*b^(l-1)
  let T := clock78 b*b^(l-1)
  change L ≤ Y at le
  change 100*(Y+K*(2*bill b l+1)) ≤ 3*b^l at fee
  change T ≤ s at time
  have up : row02 b < b := by unfold row02; omega
  have past : clock78 b < b := by unfold clock78; omega
  have small : coefficient b (↑g+q) T Y ≤ d-1 := by
    unfold coefficient T Y
    rw [digits_shift hb',digits_shift hb',digits_small hb' _ up,digits_small hb' _ past]
    have := src.span
    unfold row02 clock78
    omega
  obtain ⟨p,ok,phase⟩ := word.phase
  have all (t : Nat) (hl : s ≤ t) (hu : t ≤ b^l) : 100*x t ≤ 3*b^l := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases low : x t < Y
      · omega
      have prior (j : Nat) (hj : s ≤ j) (last : j < t) : x j < b^l := by
        have := ih j last hj (by omega)
        omega
      have top : BeforeTop b (↑g+q) (b^(l+1)) s t x := by
        refine ⟨word.ordinary hu (fun j hj last => ?_),fun j hj last => ?_⟩
        · have := prior j hj last
          omega
        have := prior j hj last
        omega
      obtain ⟨u,h₁,h₂,entry,above⟩ := top.excess_start hb' (Nat.le_refl _) hl (Nat.le_refl _)
        (show x s ≤ Y+2*bill b l by omega) (by omega) (by omega)
      have clock (j : Nat) (h : u ≤ j) (e : j < t) : digits b j = digits b T+digits b (j-T) :=
        top_digit hb' (by omega) past (by change T ≤ j; omega) (by omega)
      have space (j : Nat) (h : u ≤ j) (e : j < t) : digits b (x j) = digits b Y+digits b (x j-Y) :=
        top_digit hb' (by omega) up (above j h (by omega)) (prior j (by omega) e)
      obtain ⟨seg,tag⟩ := WidePrice.strip hb' (top.portion.restrict h₁ (Nat.le_refl _))
        (phase.restrict (Nat.zero_le u) hu) (by omega : T ≤ u) (by omega) above clock space
      have shift := src.rot (l-1) (by omega) T (Nat.dvd_mul_left _ _) p ok
      have bound := src.peak small (by omega : u-T ≤ t-T) seg shift tag
      rw [drop_eval _ _ (by omega : T ≤ t),drop_eval _ _ (by omega : T ≤ u)] at bound
      have := Nat.mul_le_mul_left K (by omega : x u-Y+1 ≤ 2*bill b l+1)
      omega
  exact all _ hs (Nat.le_refl _)

end Classification.General.PreShort
