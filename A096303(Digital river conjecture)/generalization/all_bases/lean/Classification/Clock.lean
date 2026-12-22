import Classification.Chain

namespace Classification.Clock

open ZeroCycle.Short
variable (R : Radix)
local notation "b" => R.b
local notation "D" => R.D

/-- An assigned row i and signed distance w from its rightmost point. -/
def pos (h i : Nat) (w : Int) : Nat := (((i+1)*b^h:Nat)-1-w : Int).toNat

def Valid (h : Nat) (w : Int) : Prop := -(b^h:Nat) ≤ w ∧ w < (b^h:Nat)

def drift (h a : Nat) := b^h-D*h-a

/-- Tentative distance, before deciding whether to repeat row i. -/
def trial (h a i : Nat) (w : Int) : Int :=
  if 0≤w then w+R.s w.toNat+a-R.s i
  else w+(D*h:Nat)+a-R.s (-1-w).toNat-R.s (i+1)

variable {h a i j : Nat} {w z : Int}

theorem posEq (i : Nat) (hw : w<(b^h:Nat)) :
    (pos R h i w : Int)=((i+1)*b^h:Nat)-1-w := by
  have := Nat.le_mul_of_pos_left (b^h) (by omega : 0<i+1)
  unfold pos;omega

theorem reset (h i : Nat) (z : Int) :
    pos R h i (z-(b^h:Nat))=pos R h (i+1) z := by
  unfold pos
  rw [Nat.succ_mul (i+1)]
  congr 1;omega

theorem start (h u : Nat) : pos R h 0 ((b^h:Nat)-1-(u:Int))=u := by
  unfold pos
  rw [Nat.one_mul]
  omega

theorem step (fit : D*h+a≤b^h) (ok : Valid R h w) (i : Nat) :
    R.T (drift R h a) (pos R h i w)=pos R h (i+1) (trial R h a i w) := by
  obtain ⟨low,high⟩ := ok
  have eq := posEq R i high
  unfold Radix.T Radix.F drift trial
  split
  · have hu : w.toNat<b^h := by omega
    have t := R.complement h w.toNat hu
    have id : pos R h i w=i*b^h+(b^h-1-w.toNat) := by
      rw [Nat.succ_mul] at eq
      omega
    rw [id,R.prefixSum _ _ _ (by omega)]
    unfold pos
    rw [Nat.succ_mul (i+1),Nat.succ_mul i]
    omega
  · have hu : (-1-w).toNat<b^h := by omega
    have id : pos R h i w=(i+1)*b^h+(-1-w).toNat := by omega
    rw [id,R.prefixSum _ _ _ hu]
    unfold pos
    rw [Nat.succ_mul (i+1)]
    omega

theorem repeatSmall (fit : D*h+a≤b^h) (ok : Valid R h w)
    (big : (b^h:Nat)≤trial R h a i w) :
    0≤w ∧ 0≤trial R h a i w-(b^h:Nat) ∧
    trial R h a i w-(b^h:Nat)<(D*h+a:Nat) ∧
    Valid R h (trial R h a i w-(b^h:Nat)) := by
  obtain ⟨low,high⟩ := ok
  have := R.lowDigits h w.toNat (by omega)
  unfold Valid trial at *
  split at big <;> rename_i g
  · rw [if_pos g];omega
  omega

/-- Only the input must fit. Continuation to a further move will
    require validity of the new distance. -/
inductive Move (h a i : Nat) (w : Int) : Nat → Int → Prop
  | advance (ok : Valid R h w) (small : trial R h a i w<(b^h:Nat)) :
      Move h a i w (i+1) (trial R h a i w)
  | repeatRow (ok : Valid R h w) (big : (b^h:Nat)≤trial R h a i w) :
      Move h a i w i (trial R h a i w-(b^h:Nat))

theorem moveStep (fit : D*h+a≤b^h) (u : Move R h a i w j z) :
    R.T (drift R h a) (pos R h i w)=pos R h j z := by
  cases u with
  | advance ok _ => exact step R fit ok _
  | repeatRow ok _ => rw [step R fit ok,reset]

end Classification.Clock
