import PowerFamily.Barrier
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem postV (i x : Nat) (l : R.V ≤ i) (h : i < b^4)
    (phase : R.EqD x ((i:Int)+1)) (hx : x ≤ R.ceiling)
    (edge : i=R.V ∨ i=2*R.B → x≤R.V+D) :
    R.F x ≤ R.ceiling+R.s i := by
  have c := R.aboveCost i l h
  have ps := phase.trans ((R.digitPhase i).offset 1)
  have m := R.squareLarge
  have n := R.Blarge
  have q := R.base
  unfold ceiling V at hx ⊢
  unfold V at l edge c
  by_cases high : R.B+R.M≤x
  · let z := x-(R.B+R.M)
    have a := ps.sub R.Vphase
    have p : R.EqD z (((R.s i-2:Nat):Int)+1) := by
      unfold V at a
      rw [show (x:Int)-((R.B+R.M:Nat):Int)=z by unfold z;omega,
        show (R.s i:Int)+1-2=((R.s i-2:Nat):Int)+1 by omega] at a
      exact a
    have e := R.aboveEdge z (R.s i-2) (by unfold z;omega) p
      (by intro sm;have := edge (c.2 (by omega));unfold z;omega)
    have t := R.Vsum (x:=z) (by unfold z;omega)
    rw [V,show R.B+R.M+z=x by unfold z;omega] at t
    unfold F at *
    unfold z at *
    omega
  by_cases low : x<R.B
  · have := R.belowCube x low;unfold F;omega
  let z := x-R.B
  have a := ps.sub R.Bphase
  have e := R.Mphase
  have t : R.EqD z ((R.M:Int)+1+((R.s i-2:Nat):Int)) := by
    have u := e.symm.offset (1+((R.s i-2:Nat):Int))
    rw [show (x:Int)-R.B=z by unfold z;omega] at a
    rw [show (R.M:Int)+1+((R.s i-2:Nat):Int)=R.M+(1+((R.s i-2:Nat):Int)) by omega]
    apply EqD.trans _ u
    rwa [show (1:Int)+(1+((R.s i-2:Nat):Int))=R.s i+1-(1:Int) by omega]
  have f := R.belowSquare z (R.s i-2) (by unfold z;omega) t
  have s := R.oneAbove (x:=z) (by unfold z;omega)
  rw [show R.B+z=x by unfold z;omega] at s
  unfold F at *
  unfold z at *
  omega

theorem capStep (i x : Nat) (h : i < b^4) (phase : R.EqD x ((i:Int)+1))
    (hx : x≤R.cap i) : R.F x ≤ R.cap (i+1)+R.s i := by
  have l := R.Blarge
  have m := R.squareLarge
  have q := R.base
  have p := R.low
  have range := (R.capRange i).2
  by_cases h1 : i<R.B-R.M
  · rw [cap,if_pos (by omega : i ≤ R.B-R.M)] at hx
    rw [cap,if_pos (by omega : i+1 ≤ R.B-R.M)]
    exact R.firstThird _ _ h1 phase hx
  by_cases h2 : i<R.B
  · have a := R.preB i x (by omega) h2
      (by unfold cap at hx;repeat' first | omega | split at hx)
      (by intro e;rw [cap,if_pos (by omega : i ≤ R.B-R.M)] at hx;omega)
    unfold cap V ceiling
    unfold V
    repeat' first | omega | split
  by_cases h3 : i<R.V
  · have h4 : R.B+(i-R.B)=i := by omega
    have e := R.mid (i-R.B) x (by unfold V at *;omega) (by rwa [h4]) (by
      rw [cap,if_neg (by omega : ¬i ≤ R.B-R.M),if_neg h2,if_pos h3] at hx
      omega)
    rw [h4] at e
    unfold cap ceiling V
    unfold V at *
    repeat' first | omega | split
  have e := R.postV i x (by omega) h phase (by omega) (by
    intro t
    rw [cap,if_neg (by unfold V at *;omega : ¬i ≤ R.B-R.M),if_neg h2,
      if_neg h3,if_pos t] at hx
    exact hx)
  rw [cap,if_neg (by omega : ¬i+1≤R.B-R.M),if_neg (by omega : ¬i+1<R.B),
    if_neg (by omega : ¬i+1<R.V)]
  split
  next a =>
    have lt : i+1=2*R.B := by omega
    have t := R.oneAbove (x:=R.B-1) (by omega)
    rw [show R.B+(R.B-1)=i by omega] at t
    have d := R.complement 3 0 (R.pow_pos 3)
    change R.s (R.B-1-0)+_=_ at d
    rw [Nat.sub_zero,R.s_zero] at d
    unfold ceiling V at *
    have := R.belowTwo x (by omega)
    unfold F
    omega
  exact e

end PowerFamily.Radix
