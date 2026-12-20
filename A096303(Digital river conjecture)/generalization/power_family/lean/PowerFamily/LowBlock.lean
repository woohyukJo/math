import PowerFamily.Reverse
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def count0 (l : Nat) : Nat := if l=0 then 1 else if l=1 then 2 else 5
def counter (l t : Nat) := count0 l + (count0 l+l-t)
def lowTop (l t : Nat) : Int := (D:Int)*counter l t + t-l-1
def lowEnd (l : Nat) : Int := (D:Int)*(counter l 0+1:Nat)-l-2

theorem countBounds {l : Nat} (hl : l≤2) :
    1≤count0 l ∧ count0 l≤5 ∧ count0 l+l≤7 ∧ counter l 0≤12 := by
  unfold counter count0
  repeat' first | omega | split

theorem counterBounds {l t : Nat} (hl : l≤2) : 1≤counter l t ∧ counter l t≤12 := by
  have := countBounds hl
  unfold counter at *
  omega

theorem lowRange {l t : Nat} (hl : l≤2) (ht : t≤D) :
    0≤R.lowTop l t ∧ R.lowTop l t≤13*D := by
  have h := counterBounds (t:=t) hl
  have u := Nat.mul_le_mul_left D h.1
  have k := Nat.mul_le_mul_left D h.2
  have := R.low
  unfold lowTop
  omega

theorem lowEndCap {l : Nat} (hl : l≤2) : R.lowEnd l ≤ 13*D := by
  have := countBounds hl
  have := Nat.mul_le_mul_left D (show counter l 0+1≤13 by omega)
  unfold lowEnd
  omega

theorem lowBegin {l : Nat} (hl : l≤2) : (D:Int)-1 ≤ R.lowTop l D := by
  have u := Nat.mul_le_mul_left D (counterBounds (t:=D) hl).1
  have := R.low
  unfold lowTop
  omega

theorem lowShift {l : Nat} (hl : l<2) : R.lowEnd l ≤ R.lowTop (l+1) D := by
  have a := R.low
  have bnd : counter (l+1) D = count0 (l+1) := by
    have := countBounds (l:=l+1) hl
    unfold counter
    omega
  have e : counter l 0 = count0 (l+1) := by
    rcases (show l=0 ∨ l=1 by omega) with rfl|rfl <;> decide
  unfold lowEnd lowTop
  rw [bnd,e,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
  omega

theorem lowFormula {w : Nat} {a : Int}
    (l : 1≤w) (u : w≤12) (lo : -2≤a) (hi : a≤D) :
    let x := ((D:Int)*w+a-1).toNat
    R.s x + 1 = if (w:Int)<a then a else a+(D:Int) := by
  have h := R.low
  have eq := R.base
  have p := Nat.mul_le_mul_left D l
  have q : b*w=D*w+w := by rw [R.base,Nat.succ_mul]
  dsimp only
  split
  next gt =>
    let r := (a-1-w).toNat
    have t := R.digit w r (by unfold r;omega)
    rw [R.small w (by omega)] at t
    rw [show ((D:Int)*w+a-1).toNat=b*w+r by unfold r;omega,t]
    unfold r;omega
  next le =>
    let r := ((b:Int)+a-1-w).toNat
    have t := R.digit (w-1) r (by unfold r;omega)
    rw [R.small (w-1) (by omega)] at t
    have g : b*(w-1)+b=b*w := by rw [← Nat.mul_succ,show (w-1).succ=w by omega]
    rw [show ((D:Int)*w+a-1).toNat=b*(w-1)+r by unfold r;omega,t]
    unfold r;omega

theorem lowStep {l t : Nat} (hl : l ≤ 2) (ht : t≤D) :
    R.RevMove ((t:Int)-l) (R.lowTop l t) (if t=0 then R.lowEnd l else R.lowTop l (t-1)) := by
  let w := counter l t
  let a := (t:Int)-l
  let v := if t=0 then R.lowEnd l else R.lowTop l (t-1)
  have size := R.squareLarge
  have pos := R.low
  have q := R.Blarge
  have hw : 1≤w ∧ w≤12 := counterBounds hl
  have hD := Nat.mul_le_mul_left D hw.1
  have r := R.lowRange hl ht
  have e : v=(D:Int)*w+a-2+(if (w:Int)<a then 0 else D) := by
    unfold v
    by_cases h : t=0
    · subst t
      rw [if_pos rfl,if_neg (by unfold a;omega : ¬(w:Int)<a)]
      unfold lowEnd w a
      rw [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
      omega
    rw [if_neg h]
    unfold lowTop
    split
    next small =>
      have m : counter l (t-1)=w := by unfold w a counter at *;omega
      rw [m];unfold a;omega
    next large =>
      have m : counter l (t-1)=w+1 := by unfold w a counter at *;omega
      rw [m,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
      unfold a;omega
  change R.RevMove a _ v
  have low : (D:Int)*w+a-1=R.lowTop l t := by unfold lowTop w a;omega
  have h : -2≤a ∧ a≤D := by unfold a;omega
  apply R.revMove _ _ _ h.1 (by split at e <;> omega) (by omega)
  intro x hx phase
  let z := (R.lowTop l t).toNat
  have ph : R.EqD z (a-1) := ⟨w,by unfold z;omega⟩
  have m := R.monotone (phase.trans ph.symm) (by unfold z;omega)
    (by change z<R.B;unfold z;omega)
  have c := R.lowFormula hw.1 hw.2 h.1 h.2
  dsimp only at c
  rw [low] at c
  unfold F z at *
  split at e <;> split at c <;> omega

end PowerFamily.Radix
