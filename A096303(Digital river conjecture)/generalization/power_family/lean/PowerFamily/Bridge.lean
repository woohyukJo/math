import PowerFamily.FirstDescent
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem first : R.Collapse (R.param R.k₁) 0 := by
  have l := R.k₀_bounds
  have d := R.low
  have g := R.Hbounds
  have q : R.B < b^(R.k₀-1) := R.powStrict (by omega : 3<R.k₀-1)
  have h : 2*R.B < b^R.k₀ := R.double (by omega : 3<R.k₀)
  let input := fun x : Int => -3*(D:Int)-3≤x ∧ x≤(R.M:Int)+13*D ∧ R.EqD x (-1)
  apply collapseVia (s:=R.seedSetup) q input
    ⟨_,fun x hx => R.seedRun x hx⟩
  intro y tr
  have u := (mainTrack tr).single rfl l.1 rfl
  rw [show b^R.k₀+b^R.k₀-b^R.k₀=b^R.k₀ by omega] at u
  have v := tailBound (flag:=true) tr (R.Hforward 0)
    (by have e := R.Hentry;unfold p₀ at e;rw [Nat.mul_add] at e;omega) h u
  have a := copyPhase tr R.B q
  obtain ⟨r,e⟩ := R.Bphase
  obtain ⟨m,t⟩ := a
  have top := tr.high (R.offset 1 R.k₀ + R.B)
    (by have := R.seedSetup.offsetTime;have := R.seedSetup.tailTime;omega)
  exact ⟨fun i hi => Int.lt_of_le_of_lt (v _ hi) (by omega),
    R.seedShrink tr v,by omega,⟨r+m,by rw [Int.mul_add];omega⟩⟩

theorem k₁big : 64*(R.k₀+4) ≤ R.k₁ := by
  have l := R.k₀_bounds
  have t := R.linearGrowth (R.k₀-2) (by omega)
  have z := Nat.mul_le_mul_left (b^(R.k₀-2)) R.large
  rw [← Nat.pow_succ,show (R.k₀-2).succ=R.k₀-1 by omega] at z
  have e : b^(R.k₀-1)≤R.k₁ := R.scaleGrowth _ (by omega)
  omega

theorem clockSmall {k : Nat} (l : 7≤k) : R.U (R.param k) < b^(k-1) := by
  apply R.powStrict
  have p := R.low
  have z := R.param_eq (by omega : 0<k)
  have a := Nat.mul_le_mul_left D (show 2*2≤k by omega)
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<2*D)).mpr
  rw [Nat.mul_comm (k-1),Nat.mul_assoc,Nat.mul_sub,Nat.mul_one]
  omega

theorem clockLarge {k n : Nat} (h : 5*(n+1)≤k) :
    b^n ≤ R.W (R.param k) := by
  have p := R.low
  have e := R.param_eq (by omega : 0<k)
  have t := Nat.mul_le_mul_left D h
  rw [Nat.mul_left_comm D 5,Nat.mul_succ D n] at t
  apply R.pow_mono
  apply (Nat.le_div_iff_mul_le (by omega : 0<5*D)).mpr
  rw [Nat.mul_comm n,Nat.mul_assoc]
  omega

theorem copyCollapse {k N c M K e U : Nat} (s : R.Setup k N c M K e U)
    (prior : R.Collapse (R.param k) 0) (ub : U ≤ R.W (R.param k))
    (lower : ∀ y, TraceBounds s y → ∀ i<N,
      (M:Int)-1-y i<N ∧ (M:Int)-y i ≤ R.W (R.param k)) :
    R.Collapse K e := by
  have q := R.clockSmall s.hk
  apply collapseVia (s:=s) q (R.Within (R.param k)) prior
  intro y tr
  have l := lower _ tr
  have t := s.offsetTime
  have a := s.tailTime
  have g := (l (R.offset c k + R.U (R.param k)) (by omega)).2
  have w := tr.high (R.offset c k + R.U (R.param k)) (by omega)
  exact ⟨fun i hi => (l i hi).1,by unfold Within;omega⟩

theorem second : R.Collapse (R.param R.k₂) 0 := by
  have l := R.k₀_bounds
  have m := R.k₁big
  have d := R.low
  have z : D*R.k₁+1=b^R.k₀ := R.scaleEq _
  have p := R.pBound
  have g := R.pow_pos R.k₀
  have t := Nat.mul_le_mul_left D (show 1≤R.k₁ by omega)
  have w := R.pow_mono (by unfold p₀;omega : R.k₀+1 ≤ R.p₀)
  rw [Nat.pow_succ] at w
  have j := Nat.mul_le_mul_left (b^R.k₀) R.large
  have small := R.powStrict (by unfold p₀;omega : 6*R.p₀<R.k₁)
  have setup := R.singleSetup (k:=R.k₁) (by omega)
    (R.revMono (R.alignedPower R.p₀ (by omega)) (by omega) (by omega) (Nat.le_refl _)) small
  have size := R.clockLarge (by unfold p₀;omega : 5*(6*R.p₀+1)≤R.k₁)
  apply R.copyCollapse setup R.first size
  intro y tr
  have a := (mainTrack tr).intermediate rfl (by unfold p₀;omega) (by unfold trapH;omega)
  rw [show b^R.k₁+b^R.k₁-b^R.k₁=b^R.k₁ by omega] at a
  have bnd := R.powStrict (by unfold p₀;omega : 4*R.p₀<6*R.p₀)
  have v := tailBound tr (R.forward R.p₀ (by omega) 0)
    (by change D*R.k₁+3≤b^R.p₀;omega) (by omega) a
  intro i hi
  have := v i hi
  omega
end PowerFamily.Radix
