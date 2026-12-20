import PowerFamily.LowBlock
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

/-- Prefix cost at least D clears any previous cluster over the first 13 clocks. -/
def resetTop (j : Nat) := max (D-1) ((13-j)*D)

theorem resetRange (j : Nat) : D-1 ≤ R.resetTop j ∧ R.resetTop j ≤ 13*D := by
  have := Nat.mul_le_mul_right D (Nat.sub_le 13 j)
  unfold resetTop;omega

theorem resetStep (j : Nat) (a : Int) (ha : 1≤a) (hb : 2*(D:Int)-2-j ≤ a) :
    R.RevMove a (R.resetTop j) (R.resetTop (j+1)) := by
  have p := R.low
  have m := R.squareLarge
  have lo := (R.resetRange (j+1)).1
  have hi := (R.resetRange j).2
  have u := R.base
  apply R.revMove _ _ _ (by omega) (by omega) (by omega)
  intro z hx phase
  by_cases l : z<D
  · rw [F,R.small _ (by omega)]
    by_cases t : a-1 < (z:Int)
    · have := phase.step t;omega
    omega
  unfold resetTop at *
  have h : j<13 := by
    by_cases t : 13≤j
    · rw [Nat.sub_eq_zero_of_le t,Nat.zero_mul] at hx
      omega
    omega
  have bound : z < (13-j)*b := by
    rw [R.base,Nat.mul_succ]
    omega
  have r := R.s_div z
  have d : z/b < 13-j := (Nat.div_lt_iff_lt_mul R.pos).mpr bound
  rw [R.small (z/b) (by omega)] at r
  have := Nat.mod_lt z R.pos
  have al := (R.digitPhase z).symm.trans phase
  have lower : (R.s z:Int) ≤ a-1-D := by
    have := al.symm.step (by omega)
    omega
  have e : (13-j)*D=(13-(j+1))*D+D := by
    rw [← Nat.succ_mul,show (13-(j+1)).succ=13-j by omega]
  unfold F
  omega

/-- If the current prefix is a multiple of b, borrowing from the high
    digits gives at least D in the preceding prefix. -/
theorem beforePrefix (q : Nat) : R.s q = R.s (q+1)-1 ∨ R.s q ≥ D := by
  have e := Nat.div_add_mod q b
  have r := Nat.mod_lt q R.pos
  have d := R.base
  by_cases t : q%b<D
  · left
    have p := R.digit (q/b) (q%b+1) (by omega)
    rw [show b*(q/b)+(q%b+1)=q+1 by omega] at p
    rw [p,R.s_div q];omega
  right
  rw [R.s_div q];omega

end PowerFamily.Radix
