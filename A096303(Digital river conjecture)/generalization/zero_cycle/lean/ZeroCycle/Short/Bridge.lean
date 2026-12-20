import ZeroCycle.Short.FirstDescent
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem first : R.Collapse (R.param R.k₁) 0 := by
  have l := R.k₀_bounds
  have d := R.low
  have g := R.Hbounds
  have q : R.B < b^(R.k₀-1) := R.powStrict (by omega : 3<R.k₀-1)
  have h : 2*R.B < b^R.k₀ := R.double (by omega : 3<R.k₀)
  let input := fun x : Int => -2*(R.B:Int)≤x ∧ x≤2*(R.M:Int)+2*D ∧ R.EqD x (-1)
  obtain ⟨value,sync⟩ := R.seedRun
  apply collapseVia (s:=R.seedSetup) q input
    ⟨value,fun x hx _ => sync x hx⟩
  intro y tr
  have u := (mainTrack tr).single rfl l.1 rfl
  rw [show b^R.k₀+b^R.k₀-b^R.k₀=b^R.k₀ by omega] at u
  have v := tailBound (flag:=true) tr (R.Hforward 0)
    (by have := Nat.mul_le_mul_left D l.2.1;unfold H;omega) h u
  have a := copyPhase tr R.B q
  obtain ⟨r,e⟩ := R.Bphase
  obtain ⟨m,t⟩ := a
  have top := tr.high (R.offset 1 R.k₀ + R.B)
    (by have := R.seedSetup.offsetTime;have := R.seedSetup.tailTime;omega)
  have f := v (R.offset 1 R.k₀ + R.B) (by have := R.seedSetup.offsetTime;omega)
  have lo : -2*(R.B:Int) ≤ y (R.offset 1 R.k₀+R.B)-(b^R.k₀:Nat) := by
    by_cases low : y (R.offset 1 R.k₀+R.B)-(b^R.k₀:Nat)< -2*(R.B:Int)
    · have gap : R.EqD (-2*(R.B:Int)+1) (y (R.offset 1 R.k₀+R.B)-(b^R.k₀:Nat)) :=
        ⟨-r-r-r-m,by rw [Int.mul_sub,Int.mul_sub,Int.mul_sub,Int.mul_neg];omega⟩
      have := gap.step (by omega);omega
    omega
  exact ⟨fun i hi => Int.lt_of_le_of_lt (v _ hi) (by omega),
    lo,by omega,⟨r+m,by rw [Int.mul_add];omega⟩⟩

theorem k₁big : 64*(R.k₀+4) ≤ R.k₁ := by
  have l := R.k₀_bounds
  have t := Nat.pow_le_pow_left R.large 4
  have := R.pow_mono (by omega : 4≤R.k₀-1)
  have e : b^(R.k₀-1)≤R.k₁ := R.scaleGrowth _ (by omega)
  omega

theorem clockSmall {k : Nat} (l : 5≤k) : R.U (R.param k) < b^(k-1) := by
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
  have w := R.pow_mono (by omega : R.k₀+1 ≤ R.p₀)
  rw [Nat.pow_succ] at w
  have j := Nat.mul_le_mul_left (b^R.k₀) R.large
  have small := R.powStrict (by omega : 6*R.p₀<R.k₁)
  have setup := R.singleSetup (k:=R.k₁) (by omega)
    (R.revMono (R.alignedPower R.p₀ (by omega)) (by omega) (by omega) (Nat.le_refl _)) small
  have size := R.clockLarge (by omega : 5*(6*R.p₀+1)≤R.k₁)
  apply R.copyCollapse setup R.first size
  intro y tr
  have a := (mainTrack tr).intermediate rfl (by omega) (by unfold trapH;omega)
  rw [show b^R.k₁+b^R.k₁-b^R.k₁=b^R.k₁ by omega] at a
  have bnd := R.powStrict (by omega : 4*R.p₀<6*R.p₀)
  have v := tailBound tr (R.forward R.p₀ (by omega) 0)
    (by change D*R.k₁+3≤b^R.p₀;omega) (by omega) a
  intro i hi
  have := v i hi
  omega
end ZeroCycle.Short.Radix
