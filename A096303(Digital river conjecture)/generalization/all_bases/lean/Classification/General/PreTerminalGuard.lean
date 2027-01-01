import Classification.General.PreTerminalShift

/-! A single reversed comparison protects a penultimate mark
through the full deadline, even when the forward path rises above
the final target and then falls below it again. -/
namespace Classification.General.PreTerminal.Stage

variable {b k L U lo hi : Nat} {d g : Int} {allow : Int → Prop} {x : Nat → Nat}

private def back (b k : Nat) (x : Nat → Nat) (s : Nat) :=
  b^(k+2)-1-x (b^(k+1)-s)

private theorem reverse (hb : 2 ≤ b) (cost : 1 ≤ g)
    (path : ExactPortion b g lo hi x) (stop : hi ≤ b^(k+1)) :
    Reverse.Segment b (-((b-1 : Nat) : Int)-g) ((b-1)*(k+1)) (b^(k+1)-hi)
      (b^(k+1)-lo) (back b k x) := by
  intro s ls us
  let t := b^(k+1)-1-s
  have low : lo ≤ t := by unfold t; omega
  have high : t < hi := by unfold t; omega
  have clock := digits_complement hb (k+1) t (by omega)
  rw [show b^(k+1)-1-t=s by unfold t; omega] at clock
  have step := path t low high
  unfold Chart.positive at step
  have endpt : back b k x s = b^(k+2)-1-x (t+1) := by
    unfold back
    rw [show b^(k+1)-s=t+1 by unfold t; omega]
  by_cases small : back b k x s ≤ (b-1)*(k+1)
  · exact Or.inl small
  have inside : x t < b^(k+2) := by omega
  have state := digits_complement hb (k+2) (x t) inside
  rw [Nat.mul_succ (b-1) (k+1)] at state
  have init : back b k x (s+1) = b^(k+2)-1-x t := by
    unfold back
    rw [show b^(k+1)-(s+1)=t by unfold t; omega]
  exact Or.inr ⟨b^(k+2)-1-x t,Nat.le_of_eq init.symm,by omega⟩

/-- The reverse height starts no more than a small floor above B.
Subtract the pivot B. The resulting cost is covered by half_ceiling
and the entire residual bound is smaller than B. -/
theorem guard (h : Stage b g d allow L U k) (path : ExactPortion b g lo hi x)
    (ord : lo ≤ hi) (stop : hi ≤ b^(k+1))
    (initial : b^(k+2) ≤ x lo+b^(k+1)+gap b U (k+2)) :
    b^(k+2) ≤ x hi + 2*b^(k+1) := by
  let F := gap b U (k+2)+entry b L (k+1)
  have hb := h.base
  have cost := h.cost
  have size : 3*b*F < b^(k+1) := h.floor
  have large : (b-1)*(k+1) < F := by
    have := fresh b L (k+1)
    have := Nat.mul_le_mul (by omega : b-1 ≤ b) (by omega : k+1 ≤ k+1+2)
    unfold F
    omega
  have seg := reverse h.hb cost path stop
  have moved := seg.pivot (F:=F) (r:=k+1) h.hb (by omega) (by omega)
  have start : back b k x (b^(k+1)-lo)-b^(k+1) ≤ F := by
    unfold back F
    rw [Nat.sub_sub_self (by omega : lo ≤ b^(k+1))]
    omega
  have bound := Reverse.half_ceiling (by omega : 11 ≤ b) (by omega : 1 ≤ F)
    (by omega : b^(k+1)-hi ≤ b^(k+1)-lo)
    (moved.weaken (by unfold Reverse.ceilingCost; omega) (Nat.le_refl _)) start
  change back b k x (b^(k+1)-hi)-b^(k+1) < 3*b*F at bound
  unfold back at bound
  rw [Nat.sub_sub_self stop] at bound
  omega

end Classification.General.PreTerminal.Stage
