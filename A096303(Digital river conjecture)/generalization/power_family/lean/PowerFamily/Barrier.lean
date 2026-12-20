import PowerFamily.Edge
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

/-- Piecewise barrier before the last return segment. -/
def cap (i : Nat) :=
  if i≤R.B-R.M then i+R.M
  else if i<R.B then R.B+2*D
  else if i<R.V then i+b
  else if i=R.V ∨ i=2*R.B then R.V+D else R.ceiling

theorem capRange (i : Nat) : R.M ≤ R.cap i ∧ R.cap i ≤ R.ceiling := by
  have := R.Blarge
  have := R.squareLarge
  have := R.base
  unfold cap ceiling V
  repeat' first | omega | split

theorem firstThird (i x : Nat) (hi : i < R.B-R.M)
    (ph : R.EqD x ((i:Int)+1)) (hx : x ≤ i+R.M) :
    R.F x ≤ i+1+R.M+R.s i := by
  have q : R.EqD x ((i+R.M:Nat):Int) := by
    rw [Int.natCast_add]
    exact ph.trans ((EqD.refl _).add R.Mphase.symm)
  have t := R.monotone q hx (by change _<R.B;omega)
  have d := R.subadd i R.M
  have e : R.s R.M=1 := R.powSum _
  unfold F at *
  omega

theorem preB (i x : Nat) (hi : R.B-R.M ≤ i) (hu : i < R.B)
    (hx : x ≤ R.B+2*D) (hfirst : i=R.B-R.M → x≤R.B) :
    R.F x ≤ R.B+2*D+R.s i ∧ (i+1=R.B → R.F x ≤ R.B+1+R.s i) := by
  have l := R.Blarge
  have m := R.squareLarge
  have d := R.base
  have a : R.B-R.M=R.seedTime := by rw [R.cube];omega
  have c := R.prefixSum D 2 (i-R.seedTime) (by change _<R.M;rw [R.cube] at hu;omega)
  change R.s (R.seedTime+(i-R.seedTime))=_ at c
  rw [show R.seedTime+(i-R.seedTime)=i by omega,R.small D (by omega)] at c
  have last : i+1=R.B → R.s i=3*D := by
    intro t
    have e := R.complement 3 0 (R.pow_pos 3)
    change R.s (R.B-1-0)+_=_ at e
    rw [Nat.sub_zero,R.s_zero,show R.B-1=i by omega] at e
    omega
  unfold F
  by_cases h : x<R.B
  · have := R.belowCube x h;omega
  have q := R.oneAbove (x:=x-R.B) (by omega)
  rw [show R.B+(x-R.B)=x by omega] at q
  have := R.under2D (x-R.B) (by omega)
  by_cases e : i=R.B-R.M
  · have := hfirst e
    have := R.low
    omega
  have := R.s_pos (i-R.seedTime) (by omega)
  omega

theorem mid (t x : Nat) (ht : t<R.M)
    (ph : R.EqD x (((R.B+t:Nat):Int)+1)) (hx : x≤R.B+t+b) :
    R.F x ≤ R.B+t+1+b+R.s (R.B+t) ∧
      (t+1=R.M → R.F x ≤ R.V+1+R.s (R.B+t)) := by
  have m := R.Mpos
  have l := R.Blarge
  have h := R.low
  have a := R.base
  have c := R.oneAbove (x:=t) (by omega)
  have p : R.EqD x ((R.B:Int)+1+t) := by
    rw [Int.natCast_add] at ph
    rw [show (R.B:Int)+1+t=R.B+t+1 by omega]
    exact ph
  unfold V
  by_cases small : x<R.B
  · have e := R.belowB t x small p
    have d := R.belowCube x small
    have := R.squareLarge
    unfold F at *
    omega
  let z := x-R.B
  have q : R.EqD z ((t+b:Nat):Int) := by
    obtain ⟨n,e⟩ := p
    have f := (EqD.refl (R := R) (t:Int)).add R.bphase
    rw [Int.natCast_add]
    exact EqD.trans (y:=(t:Int)+1) ⟨n,by unfold z;omega⟩ f.symm
  have u := R.monotone q (by unfold z;omega) (by change _<R.B;omega)
  have v := R.oneAbove (x:=z) (by unfold z; omega)
  rw [show R.B+z=x by unfold z; omega] at v
  have w := R.subadd t b
  have sb : R.s b=1 := by simpa using R.powSum 1
  unfold F at *
  constructor
  · unfold z at *;omega
  intro endpt
  have g := R.oneAboveM (x:=D) (by omega)
  rw [R.small D (by omega),show R.M+D=t+b by omega] at g
  have r := R.complement 2 0 (R.pow_pos 2)
  change R.s (R.M-1-0)+_=_ at r
  rw [Nat.sub_zero,R.s_zero,show R.M-1=t by omega] at r
  unfold z at *
  omega

end PowerFamily.Radix
