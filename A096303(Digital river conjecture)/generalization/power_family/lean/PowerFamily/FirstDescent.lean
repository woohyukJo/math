import PowerFamily.Copy
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def nextScale (k : Nat) := (b^k-1)/D
def k₁ := R.nextScale R.k₀
def k₂ := R.nextScale R.k₁

theorem scaleEq (k : Nat) : D*R.nextScale k+1=b^k := by
  obtain ⟨n,h⟩ := R.congrS (b^k)
  rw [R.powSum] at h
  unfold nextScale
  rw [h,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ R.dPos,Nat.add_comm]

theorem scaleGrowth (k : Nat) (h : 1≤k) : b^(k-1) ≤ R.nextScale k := by
  have e := R.prefixPower (k-1)
  rw [Nat.sub_add_cancel h] at e
  have a := R.scaleEq k
  have p := R.pow_pos (k-1)
  exact Nat.le_of_mul_le_mul_left (by omega : D*b^(k-1)≤D*R.nextScale k) R.dPos

theorem singleSetup {k V : Nat} (hk : 7≤k) (r : R.Rev 1 (D*k+D) V true)
    (sm : V<b^k) : R.Setup k (b^k) 1 (b^k) (R.param (R.nextScale k)) 0 V := by
  have a := R.scaleGrowth k (by omega)
  have p := R.pow_pos (k-1)
  have t := R.param_eq (by omega : 0<R.nextScale k)
  have s := R.scaleEq k
  exact ⟨hk,rfl,Or.inl rfl,(Nat.one_mul _).symm,by decide,by omega,by omega,
    R.paramPhase (by omega),r,sm⟩

theorem seedSetup :
    R.Setup R.k₀ (b^R.k₀) 1 (b^R.k₀) (R.param R.k₁) 0 (R.M+13*D) := by
  have l := R.k₀_bounds
  have p := Nat.mul_le_mul_left D l.2.1
  rw [Nat.mul_add] at p
  have := R.square
  have := R.squareLarge
  have g : 2*R.M<b^R.k₀ := R.double (by omega : 2<R.k₀)
  exact R.singleSetup (by omega) (R.revMono R.revOne (by omega) (by omega) (by omega)) (by omega)

theorem seedRun (x : Int) (bounds : -3*(D:Int)-3≤x ∧ x≤(R.M:Int)+13*D ∧ R.EqD x (-1)) :
    R.run (R.param R.k₀) 0 0 R.B x =
      R.run (R.param R.k₀) 0 0 R.seedTime ((D:Int)*(R.k₀-3:Int)-2) := by
  let y := fun i => R.run (R.param R.k₀) 0 i (R.B-i) x
  have tr : R.Trace (R.param R.k₀) 0 R.B y := by
    intro i hi
    unfold y
    rw [show R.B-i=1+(R.B-(i+1)) by omega,R.runSplit,run,run,Nat.add_zero]
  have e : y R.B=x := by unfold y;rw [Nat.sub_self,run]
  have t := R.seed (by omega : R.B≤R.B) tr (by rw [e];exact bounds.2.2)
    (by rw [e];exact bounds.1) (by rw [e];exact bounds.2.1)
  have h := R.traceRun tr 0 R.seedTime (by have := R.cube;omega)
  rw [Nat.zero_add,t] at h
  exact h

theorem seedShrink {y : Nat → Int} (tr : TraceBounds R.seedSetup y)
    (lower : ∀ i<b^R.k₀, ((b^R.k₀:Nat):Int)-1-y i≤2*R.B) :
    -3*(D:Int)-3 ≤ y (R.offset 1 R.k₀+R.B)-(b^R.k₀:Nat) := by
  let N := b^R.k₀
  let A := R.offset 1 R.k₀
  have h := R.k₀_bounds
  have d := R.low
  have r := R.large
  have q := R.Blarge
  have bpos : 0 < R.B := R.pow_pos _
  have v := R.Llarge
  have z := R.seedSetup.offsetTime
  change A+b^(R.k₀-1)≤N at z
  have w : A=b^(R.k₀-1) := Nat.one_mul _
  have u := R.pow_mono (by omega : 4≤R.k₀-1)
  have aux (n j : Nat) (l : R.B ≤ j) (e : j+n=4*R.B) :
      (N:Int)-1-y (A+j) ≤ 3*D+2+((j-R.B:Nat):Int) := by
    induction n generalizing j with
    | zero =>
      have := lower (A+j) (by change _<N;omega)
      change (N:Int)-1-y (A+j)≤_ at this
      omega
    | succ n ih =>
      have prev := ih (j+1) (by omega) (by omega)
      rw [← Nat.add_assoc] at prev
      let i := A+j
      have hi : i+1 < N := by unfold i;omega
      have c := R.seedSetup.offsetDigits j (by omega)
      change R.s i=1+R.s j at c
      have c1 := R.digitUnder (k:=3) (d:=4) (x:=j) (by omega) (by change _<4*R.B;omega)
      change (N:Int)-1-y (i+1)≤_ at prev
      change (N:Int)-1-y i ≤ _
      by_cases a : (N:Int)≤y (i+1)
      · have := tailHigh tr i (by omega) a
        change (N:Int)-1-y i ≤ _ at this
        omega
      let x := ((N:Int)-1-y (i+1)).toNat
      have xh : x≤2*R.B := by
        have t := lower (i+1) hi
        change (N:Int)-1-y (i+1) ≤ _ at t
        unfold x;omega
      let m := N-1-i
      have t := tailUpdate tr i m (by change _=N;unfold m;omega) (by change y (i+1)<(N:Int);omega)
        x (by unfold x;omega) (by change _<N;omega)
      have di := R.complement R.k₀ i (by exact Nat.lt_of_succ_lt hi)
      change R.s m + R.s i=_ at di
      have dx := R.digitUnder (k:=3) (d:=3) (x:=x) (by omega) (by change _<3*R.B;have := R.squareLarge;omega)
      have big := Nat.mul_le_mul_left D h.1
      unfold F at t
      change (N:Int)-1-y i = (x+R.s x : Nat)-((R.s m+(1-1:Nat):Nat):Int) at t
      unfold x at *
      omega
  have g := aux (3*R.B) R.B (by omega) (by omega)
  change _≤y (A+R.B)-(N:Int)
  omega

end PowerFamily.Radix
