import PowerFamily.Signed
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem smallMultiple (v r : Nat) (hv : v ≤ D) (hr : r < D) :
    R.s (D*v+r) = if v ≤ r then r else r+D := by
  have a := R.base
  have e : b*v=D*v+v := by rw [R.base,Nat.succ_mul]
  split
  next h =>
    rw [show D*v+r=b*v+(r-v) by omega,
      R.digit _ _ (by omega),R.small v (by omega)]
    omega
  next h =>
    have eq : b*(v-1)+b=b*v := by rw [← Nat.mul_succ,show (v-1).succ=v by omega]
    rw [show D*v+r=b*(v-1)+(b+r-v) by omega,R.digit _ _ (by omega),
      R.small (v-1) (by omega)]
    omega

def seedTime := D*b^2
def seedTop := R.seedTime+b

theorem topCost (r : Nat) (hr : r ≤ D) : R.s (R.seedTime+r) = D+r := by
  have a := R.base
  have l : b ≤ b^2 := by simpa using R.pow_mono (by decide : 1≤2)
  unfold seedTime
  rw [R.prefixSum _ _ _ (by omega),R.small D (by omega),R.small r (by omega)]

def state (v : Int) (r : Nat) := (D:Int)*v+r

theorem qPos (v : Int) (r : Nat) (hv : 0≤v) (hu : v ≤ D) (hr : r < D) :
    R.update (R.param R.k₀) 0 (R.seedTime+(r+1)) (R.state v r) =
    (D:Int)*(if v ≤ r then v-1 else v)+((r:Int)-1) := by
  have t := R.smallMultiple v.toNat r (by omega) hr
  have e : (D:Int)*v=((D*v.toNat:Nat):Int) := by
    rw [Int.natCast_mul,show (v.toNat:Int)=v by omega]
  have h : 0 ≤ R.state v r := by unfold state;omega
  unfold update
  rw [if_pos h,R.topCost _ (by omega)]
  unfold state
  rw [show ((D:Int)*v+r).toNat=D*v.toNat+r by omega,t]
  split <;> split <;> arith

theorem qNeg (r : Nat) (hr : r < D) :
    R.update (R.param R.k₀) 0 (R.seedTime+(r+1)) (R.state (-1) r) =
      (D:Int)*(R.k₀-3:Int)+((r:Int)-1) := by
  have k := R.k₀_bounds
  have t := R.param_eq (by omega : 0<R.k₀)
  have a := R.base
  unfold update state
  rw [Int.mul_neg,Int.mul_one,if_neg (by omega),Nat.add_zero,R.topCost _ (by omega),
    R.small _ (by omega),Int.mul_sub]
  arith

theorem endWord (v : Int) (hv : v= -1 ∨ v=0 ∨ v=(R.k₀:Int)-3) :
    R.update (R.param R.k₀) 0 R.seedTime
      (R.update (R.param R.k₀) 0 (R.seedTime+1) (R.state v 0)) =
      (D:Int)*(R.k₀-3:Int)-2 := by
  have k := R.k₀_bounds
  have a := R.base
  have d := R.dPos
  have t := R.param_eq (by omega : 0<R.k₀)
  have pos := Nat.mul_le_mul_left D (show 3+1 ≤ R.k₀ by omega)
  have z : R.s R.seedTime = D := by simpa using R.topCost 0 (by omega)
  have e : R.update (R.param R.k₀) 0 R.seedTime ((D:Int)*(R.k₀-3:Int)-1) =
      (D:Int)*(R.k₀-3:Int)-2 := by
    have bnd := R.smallMultiple (R.k₀-4) (D-1) (by omega) (by omega)
    rw [if_pos (by omega)] at bnd
    have eq : (D:Int)*(R.k₀-3:Int)-1 = ((D*(R.k₀-4)+(D-1) : Nat):Int) := by
      rw [Nat.mul_sub,Int.mul_sub]
      arith
    unfold update
    rw [if_pos (by omega),z,show ((D:Int)*(R.k₀-3:Int)-1).toNat =
        D*(R.k₀-4)+(D-1) by omega,bnd]
    omega
  rcases hv with h|h|h
  · subst v
    rw [R.qNeg 0 d]
    exact e
  · subst v
    rw [R.qPos 0 0 (by omega) (by omega) d,if_pos (by omega)]
    unfold update
    simp only [Int.natCast_zero,Int.zero_sub,Int.mul_neg,Int.mul_one]
    rw [if_neg (by omega),Nat.add_zero,z,show (-1-(-(D:Int)+ -1)).toNat=D by omega,
      R.small D (by omega),Int.mul_sub]
    arith
  subst v
  rw [R.qPos _ 0 (by omega) (by omega) d,if_neg (by omega)]
  exact e
end PowerFamily.Radix
