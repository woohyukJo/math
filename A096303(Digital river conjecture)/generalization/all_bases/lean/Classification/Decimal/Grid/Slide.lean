import Classification.Decimal.Grid.Wait

namespace Classification.Decimal.Grid
open Envelope

/-- Moving the clock and position prefixes together lowers the effective
    coefficient by one. The endpoint allowance gives the next input bound. -/
theorem slideBlock {k c X V n : Nat} (hk : 84≤k) (hc : 4≤c ∧ c≤5)
    (lim : X+(n+1)≤10000) (cost : ∀ t≤n, D.s (V+t)=D.s (X+t)+1)
    (lower : Bound (c-1) 0 (10^(k+4)) (pad k c)
      (10^(k+4)+pad k c) (10^(k+4)+pad k c)) :
    Block c 0 (space k V) ((n+1)*10^(k+4)) (space k X) (pad k c)
      (space k (n+1)+pad k c) (space k (n+1)+pad k c) := by
  have room : 9*(k+9)+c≤pad k c := by
    have g : 300*(k-(4*c+1))+600<10^(k-(4*c+1)) := Reverse.growth D _ (by omega)
    unfold pad;omega
  have blocks (t : Nat) (ht : t≤n) :
      Block c 0 (space k V+t*10^(k+4)) (10^(k+4)) (space k X+t*10^(k+4))
        (pad k c) (10^(k+4)+pad k c) (10^(k+4)+pad k c) := by
    have shift (A : Nat) : space k A+t*10^(k+4)=space k (A+t) := (Nat.add_mul _ _ _).symm
    rw [shift,shift]
    apply translate (Q:=V+t) (n:=k+4) _ _ lower
    · rw [spaceDigits,cost t ht];omega
    intro z hz
    have := below (by omega : X+t≤10^5) hz
    omega
  have g := concat (R:=10^(k+4)) (Nat.le_refl _) blocks
  rw [show space k (n+1)=n*10^(k+4)+10^(k+4) from Nat.succ_mul _ _,Nat.add_assoc]
  exact g

end Classification.Decimal.Grid
