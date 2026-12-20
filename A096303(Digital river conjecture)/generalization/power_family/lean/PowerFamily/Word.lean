import PowerFamily.Quotient
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def GoodQ (r : Nat) (v : Int) := -1 ≤ v ∧ v ≤ R.k₀ ∧ (v ≤ r ∨ v=(R.k₀:Int)-3)

theorem firstQ {x : Int} (ph : R.EqD x (-1))
    (lo : -3*(D:Int) ≤ x) (up : x ≤ (R.param R.k₀:Int)+D) :
    ∃ v, R.GoodQ (D-2) v ∧ R.update (R.param R.k₀) 0 (R.seedTime+D) x = R.state v (D-2) := by
  have cfg := R.k₀_bounds
  have size := R.low
  have p : 0 < (D:Int) := by omega
  have e := R.param_eq (by omega : 0 < R.k₀)
  obtain ⟨m,hm⟩ := ph
  by_cases h : 0 ≤ x
  · let v := m-1
    have l : 0 ≤ v := by
      by_cases a : m≤0
      · have := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt p)
        rw [Int.mul_zero] at this;omega
      unfold v;omega
    have u : v≤R.k₀ := by
      have a : (D:Int)*m ≤ (D:Int)*((R.k₀:Int)+1) := by rw [Int.mul_add,Int.mul_one];omega
      have := Int.le_of_mul_le_mul_left a p
      unfold v;omega
    have a : x=R.state v (D-1) := by unfold state v;rw [Int.mul_sub,Int.mul_one];omega
    refine ⟨v-1,by unfold GoodQ;omega,?_⟩
    rw [a,show R.seedTime+D=R.seedTime+(D-1+1) by omega,R.qPos _ _ l (by omega) (by omega),
      if_pos (by omega)]
    unfold state
    omega
  obtain ⟨q,hq⟩ := R.sDiff (-1-x).toNat
  have digit := R.s_self (-1-x).toNat
  have k := Nat.mul_le_mul_left D (by omega : 7≤R.k₀)
  let v := 2*m+R.k₀-q-3
  have a : R.update (R.param R.k₀) 0 (R.seedTime+D) x = R.state v (D-2) := by
    unfold update state v
    rw [if_neg h,Nat.add_zero,R.topCost _ (by omega)]
    arith
  have bnd : -((D:Int)) ≤ R.state v (D-2) ∧ R.state v (D-2) ≤ R.param R.k₀ := by
    rw [← a]
    unfold update
    rw [if_neg h,Nat.add_zero,R.topCost _ (by omega)]
    omega
  have vl : -1 ≤ v := by
    by_cases l : v ≤ -2
    · have := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt p)
      unfold state at bnd
      arith
    omega
  have vu : v≤R.k₀ := by
    apply Int.le_of_mul_le_mul_left _ p
    unfold state at bnd
    omega
  exact ⟨v,by unfold GoodQ;omega,a⟩

theorem nextQ {v : Int} {r : Nat} (hr : r+1<D) (ok : R.GoodQ (r+1) v) :
    ∃ w, R.GoodQ r w ∧ R.update (R.param R.k₀) 0 (R.seedTime+(r+1+1))
      (R.state v (r+1)) = R.state w r := by
  have := R.k₀_bounds
  unfold GoodQ at *
  by_cases l : 0≤v
  · rw [R.qPos v (r+1) l (by omega) hr]
    split
    · exact ⟨v-1,by omega,by unfold state;omega⟩
    exact ⟨v,by omega,by unfold state;omega⟩
  rw [show v= -1 by omega,R.qNeg (r+1) hr]
  exact ⟨(R.k₀:Int)-3,by omega,by unfold state;omega⟩

theorem synchronize {T : Nat} {y : Nat → Int} (ht : R.seedTop ≤ T)
    (trace : R.Trace (R.param R.k₀) 0 T y)
    (ph : R.EqD (y R.seedTop) (-1))
    (lo : -3*(D:Int) ≤ y R.seedTop) (up : y R.seedTop ≤ (R.param R.k₀:Int)+D) :
    y R.seedTime=(D:Int)*(R.k₀-3:Int)-2 := by
  have d := R.low
  have t : R.seedTop=R.seedTime+D+1 := by unfold seedTop;rw [R.base,Nat.add_assoc]
  obtain ⟨v,a,g⟩ := R.firstQ ph lo up
  rw [t,← trace _ (by omega)] at g
  have aux (n r : Nat) (h : r+n=D-2) :
      ∃ w, R.GoodQ r w ∧ y (R.seedTime+(r+2)) = R.state w r := by
    induction n generalizing r with
    | zero =>
      rw [Nat.add_zero] at h
      exact ⟨v,by rwa [h],by rw [h,show D-2+2=D by omega,g]⟩
    | succ n ih =>
      obtain ⟨w,c,e⟩ := ih (r+1) (by omega)
      obtain ⟨z,c',ez⟩ := R.nextQ (by omega) c
      refine ⟨z,c',?_⟩
      rw [trace _ (by omega),show R.seedTime+(r+2)+1=R.seedTime+(r+1+2) by omega,e]
      exact ez
  obtain ⟨u,c,g'⟩ := aux (D-2) 0 (by omega)
  rw [trace R.seedTime (by omega),trace (R.seedTime+1) (by omega)]
  rw [show R.seedTime+1+1=R.seedTime+(0+2) by omega,g']
  exact R.endWord _ (by unfold GoodQ at c;omega)
end PowerFamily.Radix
