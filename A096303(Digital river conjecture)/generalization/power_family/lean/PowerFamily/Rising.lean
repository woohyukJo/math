import PowerFamily.Gain
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def loss := 2*b+5
def levelAt (m : Nat) : Int := ((m*R.B : Nat):Int) - R.loss

def Δ := (D*(R.p₀-1)+1)*(R.M+2*b)

/-- Lower estimates at remaining clock u. Positive inputs satisfy
    the exact phase. Negative inputs recover by at least D−1. -/
structure Rising (y : Nat → Int) : Prop where
  initial : -2*(R.B:Int)-1≤y (5*R.B)
  negative : ∀ u<5*R.B, y (u+1)<0 → y (u+1)+D-1 ≤ y u
  positive : ∀ u<5*R.B, 0≤y (u+1) →
    R.EqD (y (u+1)) u ∧
    y (u+1)+D-1+R.s (y (u+1)).toNat ≤ y u+R.s u

theorem groupDigits {q e t : Nat} (hq : q≤4) (he : e<b) (ht : t<R.M) :
    R.s (q*R.B+e*R.M+t) = q+e+R.s t := by
  have m := Nat.mul_le_mul_right R.M he
  rw [Nat.succ_mul,← R.Bmul] at m
  have p := R.prefixSum q 3 (e*R.M+t) (by change _<R.B;omega)
  change R.s (q*R.B+(e*R.M+t))=_ at p
  rw [Nat.add_assoc,p,R.small q (by have := R.large;omega)]
  rw [show R.s (e*R.M+t)=e+R.s t by unfold M;rw [R.prefixSum _ _ _ ht,R.small e he]]
  omega

theorem gainLower {m : Int} (hm : m<D) (x y : Int)
    (h : 2*y+2*((D:Int)-1)*b*b ≤ 2*x +
      D*(2*b*m+(D:Int)*b+2*(m+D+((m+D+D)/D)))) :
    2*y+((R.M:Int)-1)*(D-3-2*m)-2 ≤ 2*x := by
  have d := R.dPos
  have t : (m+D+D)/D<3 :=
    (Int.ediv_lt_iff_lt_mul (by omega : (0:Int)<D)).mpr (by omega)
  have r := Int.mul_le_mul_of_nonneg_left
    (show (m+D+D)/D ≤ 2 by omega) (by omega : (0:Int)≤D)
  let z := (m+D+D)/D
  have e : 2*((D:Int)-1)*b*b-D*(2*b*m+(D:Int)*b+2*(m+D+2))
        = ((R.M:Int)-1)*(D-3-2*m)-2 := by
    rw [R.square,R.base]
    generalize R.D=k
    arith
  rw [Int.add_sub_assoc,← e]
  change (D:Int)*z≤_ at r
  change 2*y+2*((D:Int)-1)*b*b ≤ 2*x+
    D*(2*b*m+(D:Int)*b+2*(m+D+z)) at h
  generalize R.D=k at *
  generalize R.b=a at *
  arith

theorem gainStep (v : Nat) (m : Int) (q : Nat)
    (hx : m ≤ R.s v) (ph : R.EqD v q) :
    (R.s q:Int) ≤ R.s v+D*(((R.s q:Int)-m)/D) := by
  obtain ⟨n,eq⟩ := ((R.digitPhase v).symm.trans ph).trans (R.digitPhase q)
  have d := R.dPos
  have p : -n ≤ ((R.s q:Int)-m)/D := by
    rw [Int.le_ediv_iff_mul_le (by omega : 0<(D:Int)),Int.neg_mul,Int.mul_comm]
    omega
  have u := Int.mul_le_mul_of_nonneg_left p (by omega : (0:Int)≤D)
  rw [Int.mul_neg] at u
  omega

theorem gainGroup {v : Nat → Int} (h : R.Rising v) (q e m : Nat)
    (hq : q≤3) (he : e<b) (hm : (q:Int)+e-m<D)
    (height : ∀ t<R.M, (m=0 ∨ 0≤v (q*R.B+e*R.M+t+1)) ∧
      m ≤ R.s (v (q*R.B+e*R.M+t+1)).toNat) :
    2*v (q*R.B+(e+1)*R.M) + ((R.M:Int)-1)*(D-3-2*((q:Int)+e-m))-2 ≤
      2*v (q*R.B+e*R.M) := by
  rw [Nat.succ_mul,← Nat.add_assoc]
  apply R.gainLower hm
  apply R.gainRows
  intro i hi
  let t := q*R.B+e*R.M+i
  have l : t<5*R.B := by
    have a := Nat.mul_le_mul_right R.M he
    rw [Nat.succ_mul,← R.Bmul] at a
    have := Nat.mul_le_mul_right R.B hq
    unfold t
    omega
  have d := R.groupDigits (by omega : q≤4) he hi
  change R.s t=_ at d
  have z : (q:Int)+e-m+R.s i = (R.s t:Int)-m := by omega
  rw [z]
  obtain ⟨low,bnd⟩ := height i hi
  change m=0 ∨ 0 ≤ v (t+1) at low
  change m ≤ R.s (v (t+1)).toNat at bnd
  by_cases neg : v (t+1)<0
  · have g : m=0 := low.resolve_right (by omega)
    have u := h.negative t l neg
    have n : 0 ≤ ((R.s t:Int)-m)/D :=
      Int.ediv_nonneg (by omega) (by omega)
    have r := Int.mul_nonneg (by omega : (0:Int)≤D) n
    unfold t at *
    omega
  obtain ⟨p,a⟩ := h.positive t l (by omega)
  have w := R.gainStep (v (t+1)).toNat m t (by omega) (by
    rw [show ((v (t+1)).toNat:Int)=v (t+1) by omega]
    exact p)
  unfold t at *
  omega

end PowerFamily.Radix
