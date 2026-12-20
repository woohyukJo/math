import PowerFamily.Rising
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem slowSmall (w : Nat) (hw : w ≤ 2*b+4) : R.F w ≤ 2*b+D := by
  have d := R.low
  have l := R.base
  unfold F
  by_cases t : w<2*b
  · have := R.digitUnder (d:=2) (k:=1) (x:=w) (by omega) (by simpa)
    omega
  have x := R.digit 2 (w-2*b) (by omega)
  rw [show b*2+(w-2*b)=w by omega,R.small 2 (by omega)] at x
  omega

theorem belowPrefix (n p : Nat) (hn : 0<n) :
    R.s (n*b^p-1)=R.s (n-1)+D*p := by
  have hp := R.pow_pos p
  have e := R.prefixSum (n-1) p (b^p-1) (by omega)
  have c := R.complement p 0 hp
  rw [Nat.sub_zero,R.s_zero] at c
  have h : (n-1)*b^p+b^p=n*b^p := by
    rw [← Nat.succ_mul,show (n-1).succ=n by omega]
  rw [show (n-1)*b^p+(b^p-1)=n*b^p-1 by omega] at e
  omega

theorem lowLevel (m : Nat) (x : Int) (h : R.levelAt m ≤ x)
    (sm : x < (m*R.B:Nat)) (pos : 0≤x) :
    ((m*R.B:Nat):Int)+3*D ≤ x+1+R.s x.toNat+(2*b+D:Nat) := by
  have pm : 0<m := by by_cases p : m=0;rw [p,Nat.zero_mul] at sm;omega;omega
  let w := m*R.B-1-x.toNat
  have e : x.toNat+w=m*R.B-1 := by unfold w;omega
  have a := R.belowPrefix m 3 pm
  change R.s (m*R.B-1)=_ at a
  have t := R.subadd x.toNat w
  rw [e,a] at t
  unfold levelAt loss at h
  have z := R.slowSmall w (by omega)
  unfold F at z
  omega

theorem persistent {y : Nat → Int} (r : R.Rising y) (m : Nat) {i j : Nat}
    (l : i≤j) (u : j≤4*R.B) (init : R.levelAt m ≤ y j) : R.levelAt m ≤ y i := by
  induction l with
  | refl => exact init
  | @step t ht ih =>
    apply ih (by omega)
    have d := R.low
    have q := R.base
    have a := R.Blarge
    have z := R.squareLarge
    have lt : t<5*R.B := by omega
    change R.levelAt m ≤ y (t+1) at init
    by_cases n : y (t+1)<0
    · have := r.negative t lt n;omega
    have p := (r.positive t lt (by omega)).2
    have c := R.digitUnder (k:=3) (d:=4) (x:=t) (by omega) (by change _<4*R.B;omega)
    by_cases sm : y (t+1)<(m*R.B:Nat)
    · have := (R.lowLevel _ _ init sm (by omega))
      unfold levelAt loss at *
      omega
    unfold levelAt loss at *
    omega

theorem levelZero {y : Nat → Int} (r : R.Rising y) : R.levelAt 0 ≤ y (4*R.B) := by
  have d := R.low
  have q := R.base
  have a := R.Blarge
  have z := R.squareLarge
  have start := r.initial
  have aux (n : Nat) (i : Nat) (e : i+n=5*R.B) :
      R.levelAt 0 ≤ y i ∨ -2*(R.B:Int)-1+((n*(D-1):Nat):Int) ≤ y i := by
    induction n generalizing i with
    | zero => rw [Nat.add_zero] at e;rw [e,Nat.zero_mul];omega
    | succ n ih =>
      have t := ih (i+1) (by omega)
      by_cases neg : y (i+1)<0
      · have := r.negative i (by omega) neg
        rw [Nat.succ_mul]
        omega
      have p := (r.positive i (by omega) (by omega)).2
      have c := R.digitUnder (k:=3) (d:=5) (x:=i) (by omega) (by change _<5*R.B;omega)
      left
      unfold levelAt loss
      rw [Nat.zero_mul]
      omega
  have h := aux R.B (4*R.B) (by omega)
  have := Nat.mul_le_mul_left R.B (by omega : 3≤D-1)
  unfold levelAt loss at *
  rw [Nat.zero_mul] at *
  omega

end PowerFamily.Radix
