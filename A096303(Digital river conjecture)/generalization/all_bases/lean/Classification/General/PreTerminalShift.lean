import Classification.General.PreTerminalStage
import Classification.General.UnitCell

/-! A simple cut removes equal leading digits at different scales.
In the digit identities only inputs must be below the respective top.
The last output may overshoot. -/
namespace Classification.General.PreTerminal
open Matched Projection

variable {b k L U q t lo hi : Nat} {d g p : Int} {allow : Int → Prop} {x : Nat → Nat}

theorem remove (hb : 2 ≤ b) (start : q*b^k ≤ t) (stop : t < b^(k+1)) :
    digits b t = q+digits b (t-q*b^k) := by
  have eq := digits_top (h:=k+1) (q:=q) (t:=t-q*b^k) hb (by omega)
    (by rw [Nat.add_sub_cancel,Nat.add_sub_of_le start]; exact stop)
  rwa [Nat.add_sub_cancel,Nat.add_sub_of_le start] at eq

theorem shift (hb : 2 ≤ b) (path : ExactPortion b g lo hi x)
    (start : q*b^k ≤ lo) (stop : hi ≤ b^(k+1))
    (above : ∀ t, lo ≤ t → t ≤ hi → q*b^(k+1) ≤ x t)
    (under : ∀ t, lo ≤ t → t < hi → x t < b^(k+2)) :
    ExactPortion b g (lo-q*b^k) (hi-q*b^k) (drop (q*b^k) (q*b^(k+1)) x) := by
  let T := q*b^k
  let Y := q*b^(k+1)
  intro i left right
  have low : lo ≤ T+i := by unfold T; omega
  have high : T+i < hi := by unfold T; omega
  have pos := above _ low (Nat.le_of_lt high)
  have next := above (T+i+1) (by omega) high
  have eq := path _ low high
  have time := remove hb (Nat.le_add_right T i) (Nat.lt_of_lt_of_le high stop)
  rw [Chart.positive,remove hb pos (under _ low high),time,Nat.add_sub_cancel_left] at eq
  change (↑(x (T+(i+1))-Y : Nat) : Int) = Chart.positive b g i (x (T+i)-Y)
  rw [← Nat.add_assoc,Chart.positive]
  unfold Y
  omega

theorem tag (hb : 2 ≤ b) (phase : PortionPhase b g lo hi x p)
    (start : q*b^k ≤ lo) (ord : lo ≤ hi) (above : ∀ t, lo ≤ t → t ≤ hi → q*b^(k+1) ≤ x t) :
    PortionPhase b g (lo-q*b^k) (hi-q*b^k) (drop (q*b^k) (q*b^(k+1)) x)
      ((2:Int)^(q*b^k)*p) := by
  intro i left right
  have low : lo ≤ q*b^k+i := by omega
  have high : q*b^k+i ≤ hi := by omega
  have eq := normal_drop hb (Nat.le_add_right (q*b^k) i) (above _ low high) (phase _ low high)
  have coeff : coefficient b g (q*b^k) (q*b^(k+1)) = g := by
    rw [coefficient,digits_shift hb,digits_shift hb]
    omega
  rwa [Nat.add_sub_cancel_left,coeff] at eq

namespace Stage

variable (h : Stage b g d allow L U k)

include h

theorem hb : 2 ≤ b := Nat.le_trans (by decide) h.base

theorem jump : (b-1)*(k+2)+g.toNat ≤ b*(k+2) := by
  have := Nat.succ_mul (b-1) (k+2)
  rw [show (b-1).succ=b by have := h.base; omega] at this
  have := h.large
  have := h.price
  omega

theorem smallEntry : 20*entry b L k < b^(k+1) := by
  have := h.small
  have := entry_mono b L (by omega : k ≤ k+1)
  omega

theorem smallGap : 20*gap b U k < b^(k+1) := by
  have := h.small
  have := gap_mono b U (by omega : k ≤ k+2)
  omega

theorem phase (ok : allow p) (q : Nat) : allow ((2:Int)^(q*b^k)*p) :=
  h.rot k (by have := h.large; have := h.base; omega) _ (Nat.dvd_mul_left _ _) _ ok

theorem reach (path : ExactPortion b g lo hi x)
    (start : q*b^k ≤ lo) (endtime : hi ≤ (q+1)*b^k)
    (cell : q < b)
    (above : ∀ t, lo ≤ t → t ≤ hi → q*b^(k+1) ≤ x t)
    (under : ∀ t, lo ≤ t → t < hi → x t < (q+1)*b^(k+1)) :
    ExactPortion b g (lo-q*b^k) (hi-q*b^k) (drop (q*b^k) (q*b^(k+1)) x) := by
  apply shift h.hb path start _ above
  · intro t l u
    rw [Nat.pow_succ' (n:=k+1)]
    exact Nat.lt_of_lt_of_le (under t l u) (Nat.mul_le_mul_right _ cell)
  rw [Nat.pow_succ']
  exact Nat.le_trans endtime (Nat.mul_le_mul_right _ cell)

end Stage
end Classification.General.PreTerminal
