import Classification.Run

namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)
local notation "b" => R.b
local notation "D" => R.D

variable {h a u i r V : Nat} {w : Int}

/-- A reverse bound for y=-1-w. The clock descends from P-1 to zero.
    The bound is independent of the initial phase. -/
theorem below (fit : D*h+a≤b^h) (init : u≤b^h+D*h)
    (bound : R.Rev (2*D) (D*h) V false)
    (p : Run R h a u i r w) (hi : i<b^h) : -1-w≤(V:Int) := by
  obtain ⟨f,hf⟩ := bound (-(a:Int)) (by omega)
  suffices t : -1-w≤(f (b^h-1-i):Int) by
    have := (hf (b^h-1-i)).2.1
    omega
  induction p with
  | init =>
    have := (hf (b^h-1-0)).1
    omega
  | @repeatRow i r w _ ok big _ =>
    have := (repeatSmall R fit ok big).2.1
    omega
  | @advance i r w _ _ _ ih =>
    have past := ih (by omega)
    let t := b^h-1-(i+1)
    have eq : b^h-1-i=t+1 := by unfold t;omega
    rw [eq] at past
    have dig := R.complement h (i+1) hi
    change R.s t+_=D*h at dig
    change -1-trial R h a i w≤(f t:Int)
    unfold trial
    split
    · have := R.lowDigits h i (by omega)
      have := (hf t).1
      omega
    have g := (hf t).2.2 (-1-w).toNat (by omega) (by intro e;contradiction)
    unfold Radix.F at g
    omega

theorem safe (large : b^R.B≤h) (fit : D*h+a≤b^h) (init : u≤b^h+D*h)
    (p : Run R h a u i r w) (hi : i<b^h) :
    Valid R h w ∧ 2*(-1-w)≤(b^h:Nat) := by
  obtain ⟨V,lim,t⟩ := R.unphasedExp h large
  have := below R fit init (R.revMono t (by omega) (by omega) (Nat.le_refl _)) p hi
  have := runHigh R fit p
  have := R.pow_pos h
  unfold Valid;omega

/-- All assigned indices up to P-2 correspond to inputs below B.
    On the last row, the sign determines whether we have crossed. -/
theorem inside (hi : i<b^h) (ok : Valid R h w) :
    pos R h i w<b^(h+h) ↔ i+1<b^h ∨ 0≤w := by
  have p := posEq R i ok.2
  rw [Nat.pow_add]
  by_cases t : i+1<b^h
  · have := Nat.mul_le_mul_right (b^h) t
    rw [Nat.succ_mul (i+1)] at this
    have := ok.1
    omega
  rw [show i+1=b^h by omega] at p
  omega

/-- A repeat starts strictly inside its row and cannot itself be the
    last step out of the block. -/
theorem repeatInside (hi : i<b^h) (fit : D*h+a≤b^h) (ok : Valid R h w)
    (big : (b^h:Nat)≤trial R h a i w) :
    pos R h (i+1) (trial R h a i w)<b^(h+h) := by
  obtain ⟨_,g,_,o⟩ := repeatSmall R fit ok big
  rw [← reset]
  exact (inside R hi o).mpr (.inr g)

end Classification.Clock
