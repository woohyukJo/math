import PowerFamily.SeedCost
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def V := R.B+R.M
def ceiling := R.V+b

theorem Mpos : b<R.M := by
  have := R.base;have := R.low;have := R.squareLarge;omega

theorem Bmul : R.B = b*R.M := by
  unfold B M;rw [Nat.pow_succ,Nat.mul_comm]

theorem Blarge : 17*R.M ≤ R.B := by
  rw [R.Bmul]
  exact Nat.mul_le_mul_right _ R.large

theorem Lmul : b^4 = b*R.B := by
  unfold B; rw [Nat.pow_succ,Nat.mul_comm]

theorem Llarge : 17*R.B ≤ b^4 := by
  rw [R.Lmul]
  exact Nat.mul_le_mul_right _ R.large

theorem Mphase : R.EqD R.M 1 := R.powPhase 2
theorem Bphase : R.EqD R.B 1 := R.powPhase 3
theorem Vphase : R.EqD R.V 2 := by
  unfold V
  rw [Int.natCast_add]
  exact R.Bphase.add R.Mphase
theorem bphase : R.EqD b 1 := by simpa using R.powPhase 1

theorem oneAbove {x : Nat} (hx : x<R.B) : R.s (R.B+x)=1+R.s x := by
  simpa [R.small 1 R.nontriv,B] using R.prefixSum 1 3 x hx

theorem oneAboveM {x : Nat} (hx : x<R.M) : R.s (R.M+x)=1+R.s x := by
  simpa [R.small 1 R.nontriv,M] using R.prefixSum 1 2 x hx

theorem Vsum {x : Nat} (hx : x≤b) : R.s (R.V+x)=2+R.s x := by
  have := R.Mpos
  have := R.Blarge
  rw [V,Nat.add_assoc,R.oneAbove (by omega),R.oneAboveM (by omega)]
  omega

theorem under2D (x : Nat) (h : x≤2*D) : R.s x ≤ D := by
  have a := R.base
  by_cases l : x<b
  · rw [R.small _ l];omega
  have e := R.digit 1 (x-b) (by omega)
  rw [Nat.mul_one,show b+(x-b)=x by omega,R.small 1 R.nontriv] at e
  omega

theorem belowCube (x : Nat) (h : x<R.B) : R.s x ≤ 3*D := by
  have := R.lowDigits 3 x h
  omega

theorem belowTwo (x : Nat) (h : x<2*R.B-1) : R.s x ≤ 3*D := by
  by_cases l : x<R.B
  · exact R.belowCube x l
  have c := R.complement 3 (x-R.B) (by change _<R.B;omega)
  have p := R.s_pos (R.B-1-(x-R.B)) (by omega)
  have e := R.oneAbove (x:=x-R.B) (by omega)
  rw [show R.B+(x-R.B)=x by omega] at e
  unfold B at *
  omega

theorem aboveCost (i : Nat) (h : R.V≤i) (l : i<b^4) :
    2 ≤ R.s i ∧ (R.s i=2 → i=R.V ∨ i=2*R.B) := by
  have m := R.Mpos
  have e := R.Blarge
  have bp : 0<R.B := by omega
  rw [R.Lmul] at l
  let q := i/R.B
  let r := i%R.B
  have hq : q<b := (Nat.div_lt_iff_lt_mul bp).mpr l
  have hr : r<R.B := Nat.mod_lt _ bp
  have eq : i=q*R.B+r := by unfold q r; rw [Nat.mul_comm,Nat.div_add_mod]
  have s := R.prefixSum q 3 r hr
  change R.s (q*R.B+r)=_ at s
  rw [← eq,R.small _ hq] at s
  unfold V at *
  have qpos := Nat.zero_le q
  by_cases small : q≤2
  · rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with a|a|a
    · rw [a,Nat.zero_mul] at eq;omega
    · rw [a,Nat.one_mul] at eq
      have p := R.s_pos r (by omega)
      have v : R.s r=1 → r=R.M := by
        intro t
        by_cases g : r=R.M
        · exact g
        have q' : 1<r/R.M := by
          by_cases tt : r/R.M=1
          · have w := Nat.div_add_mod r R.M
            rw [tt,Nat.mul_one] at w
            have u := R.oneAboveM (x := r%R.M) (Nat.mod_lt _ (by omega))
            rw [w] at u
            have := R.s_pos (r%R.M) (by omega)
            omega
          have := (Nat.le_div_iff_mul_le (by omega : 0<R.M)).mpr
            (by rw [Nat.one_mul];omega : 1*R.M≤r)
          omega
        rw [R.Bmul] at hr
        have d := R.prefixSum (r/R.M) 2 (r%R.M) (Nat.mod_lt _ (by change 0<R.M;omega))
        change R.s (r/R.M*R.M+r%R.M)=_ at d
        rw [Nat.mul_comm,Nat.div_add_mod,R.small (r/R.M)
          ((Nat.div_lt_iff_lt_mul (by omega : 0<R.M)).mpr hr)] at d
        omega
      omega
    rw [a] at eq s
    by_cases z : r=0
    · omega
    have := R.s_pos r (by omega)
    omega
  omega

end PowerFamily.Radix
