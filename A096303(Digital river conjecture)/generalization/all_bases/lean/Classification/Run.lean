import Classification.Clock

namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)
local notation "b" => R.b
local notation "D" => R.D

/-- Input u, assigned index i, number of repeats r, and signed distance w.
    The physical time from entry is i+r. -/
inductive Run (h a u : Nat) : Nat → Nat → Int → Prop
  | init : Run h a u 0 0 ((b^h:Nat)-1-(u:Int))
  | advance {i r w} (past : Run h a u i r w) (ok : Valid R h w)
      (small : trial R h a i w<(b^h:Nat)) :
      Run h a u (i+1) r (trial R h a i w)
  | repeatRow {i r w} (past : Run h a u i r w) (ok : Valid R h w)
      (big : (b^h:Nat)≤trial R h a i w) :
      Run h a u i (r+1) (trial R h a i w-(b^h:Nat))

variable {h a i r u : Nat} {w : Int}

theorem runTime (fit : D*h+a≤b^h) (p : Run R h a u i r w) :
    Radix.iter (R.T (drift R h a)) (i+r) u=pos R h i w := by
  induction p with
  | init => exact (start R _ _).symm
  | @advance i r w _ ok _ ih =>
    rw [Nat.add_right_comm,Radix.iter_add _ (i+r) 1,ih]
    exact step R fit ok _
  | @repeatRow i r w _ ok _ ih =>
    rw [← Nat.add_assoc,Radix.iter_add _ (i+r) 1,ih,reset]
    exact step R fit ok _

theorem runHigh (fit : D*h+a≤b^h) (p : Run R h a u i r w) :
    w<(b^h:Nat) := by
  cases p with
  | init => omega
  | advance _ _ small => exact small
  | repeatRow _ ok big => exact (repeatSmall R fit ok big).2.2.2.2

/-- The unnormalized phase is the negative of the shifted physical
    residue. The exponent counts both kinds of steps. -/
theorem phase (fit : D*h+a≤b^h) (p : Run R h a u i r w) :
    R.EqD (w-i+a-1) (-((2^(i+r)*(u+drift R h a):Nat):Int)) := by
  have doubled := R.doublePhase (drift R h a) u (i+r)
  rw [runTime R fit p] at doubled
  obtain ⟨j,e⟩ := doubled
  obtain ⟨k,f⟩ := R.byPower (i+1) h
  obtain ⟨l,g⟩ := R.powPhase h
  have z := posEq R i (runHigh R fit p)
  have d : drift R h a+D*h+a=b^h := by unfold drift;omega
  refine ⟨k+l-h-j,?_⟩
  rw [Int.mul_sub,Int.mul_sub,Int.mul_add]
  omega

theorem cross (fit : D*h+a≤b^h) (p : Run R h a u i r w)
    (ok : Valid R h w) (lt : pos R h i w<b^(h+h))
    {v : Nat} (out : pos R h (i+1) (trial R h a i w)=b^(h+h)+v) :
    Gate.Cross R (h+h) (drift R h a) u v :=
  ⟨_,⟨i+r,runTime R fit p⟩,lt,(step R fit ok i).trans out⟩

/-- Only the last two assigned rows can give first entry under
    the signed bounds. In the earlier case the output distance is negative. -/
theorem earlyCross (fit : D*h+a≤b^h) (p : Run R h a u i r w)
    (ok : Valid R h w) (last : i+2=b^h) (out : trial R h a i w<0) :
    Gate.Cross R (h+h) (drift R h a) u (-1-trial R h a i w).toNat := by
  apply cross R fit p ok
  · have t := posEq R i ok.2
    have eq := Nat.succ_mul (i+1) (b^h)
    rw [show (i+1).succ=b^h from last] at eq
    rw [Nat.pow_add]
    have := ok.1
    omega
  unfold pos
  rw [show i+1+1=b^h from last,Nat.pow_add]
  omega

theorem lateCross (fit : D*h+a≤b^h) (p : Run R h a u i r w)
    (ok : Valid R h w) (last : i+1=b^h) (nonneg : 0≤w)
    (out : trial R h a i w<(b^h:Nat)) :
    Gate.Cross R (h+h) (drift R h a) u ((b^h:Nat)-1-trial R h a i w).toNat := by
  apply cross R fit p ok
  · have t := posEq R i ok.2
    rw [last] at t
    rw [Nat.pow_add];omega
  unfold pos
  rw [Nat.succ_mul (i+1),last,Nat.pow_add]
  omega

end Classification.Clock
