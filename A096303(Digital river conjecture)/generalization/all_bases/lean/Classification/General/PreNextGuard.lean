import Classification.General.PreNextCore

/-! The same reversed estimate controls two deficits. At the start
of a signed cell it protects the chart. After a hit it gives the
initial deficit allowed in the next signed cell. -/
namespace Classification.General.PreNext

private def debt (b k : Nat) (z : Nat → Int) (j : Nat) :=
  (-1-z (b^k-j)).toNat

def Control (b k F lo hi : Nat) (z : Nat → Int) :=
  ∀ t, lo ≤ t → t < hi → -↑(b^(k+1):Nat) ≤ z t →
    (0 ≤ z t → -↑F ≤ z (t+1)) ∧
    (z t < 0 → z t+↑((b-1)*k:Nat)-↑(digits b (-1-z t).toNat)-↑(digits b t) ≤ z (t+1))

variable {b k F lo hi u : Nat} {z : Nat → Int}

private theorem reverse (hb : 2 ≤ b) (ctrl : Control b k F lo hi z) (stop : hi ≤ b^k)
    (small : u ≤ hi) (prior : ∀ t, lo ≤ t → t < u → -↑(b^(k+1):Nat) ≤ z t) :
    Reverse.Segment b 0 F (b^k-u) (b^k-lo) (debt b k z) := by
  intro j l r
  let t := b^k-1-j
  have left : lo ≤ t := by unfold t; omega
  have right : t < u := by unfold t; omega
  have clock := digits_complement hb k t (by omega)
  rw [show b^k-1-t=j by unfold t; omega] at clock
  have step := ctrl t left (by omega) (prior t left right)
  have prev : debt b k z (j+1)=(-1-z t).toNat := by
    rw [debt,show b^k-(j+1)=t by unfold t; omega]
  have next : debt b k z j=(-1-z (t+1)).toNat := by
    rw [debt,show b^k-j=t+1 by unfold t; omega]
  by_cases ok : debt b k z j ≤ F
  · exact Or.inl ok
  have neg : z t < 0 := by
    by_cases le : 0 ≤ z t
    · have := step.1 le
      omega
    omega
  have := step.2 neg
  exact Or.inr ⟨(-1-z t).toNat,Nat.le_of_eq prev.symm,by omega⟩

theorem Control.safe_to {V : Nat} (ctrl : Control b k F lo hi z) (hb : 2 ≤ b)
    (bound : Reverse.Bounded b 0 F V) (size : V ≤ b^(k+1))
    (start : -↑F ≤ z lo) (stop : hi ≤ b^k) (left : lo ≤ u) (right : u ≤ hi) :
    -↑(V:Nat) ≤ z u := by
  induction u using Nat.strongRecOn with
  | ind t ih =>
    have seg := reverse hb ctrl stop right (fun j l e => by
      have := ih j e l (by omega)
      omega)
    have init : debt b k z (b^k-lo) ≤ F := by
      rw [debt,Nat.sub_sub_self (by omega : lo ≤ b^k)]
      omega
    have := bound (by omega : b^k-t ≤ b^k-lo) seg init
    rw [debt,Nat.sub_sub_self (by omega : t ≤ b^k)] at this
    omega

theorem Control.safe (ctrl : Control b k F lo hi z) (hb : 2 ≤ b)
    (bound : Reverse.Bounded b 0 F (F+F/2)) (size : F+F/2 ≤ b^(k+1))
    (start : -↑F ≤ z lo) (stop : hi ≤ b^k) (left : lo ≤ u) (right : u ≤ hi) :
    -↑(F+F/2:Nat) ≤ z u :=
  ctrl.safe_to hb bound size start stop left right

end Classification.General.PreNext
