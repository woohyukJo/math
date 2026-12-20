import ZeroCycle.Short.Paired
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem costReset {k N : Nat} (hk : 5≤k) (hn : N=b^k) (i : Nat) (hi : i≤2*N) :
    R.s i ≤ D*k+1 := by
  have d := R.low
  have a := R.base
  by_cases h : i<2*N
  · have := R.digitUnder (d:=2) (k:=k) (x:=i) (by omega) (by omega)
    omega
  have p := R.prefixSum 2 k 0 (R.pow_pos k)
  rw [← hn,Nat.add_zero,R.small 2 (by omega),R.s_zero,show 2*N=i by omega] at p
  have := Nat.mul_le_mul_left D hk
  omega

theorem costInterior {k N : Nat} (hn : N=b^k) (hk : 5≤k) (i : Nat) (l : i≤(2*D+1)*N) :
    R.s i ≤ D*k+D := by
  have p : 0<N := hn.symm ▸ R.pow_pos _
  have d := R.low
  have z := R.base
  by_cases g : i=(2*D+1)*N
  · have r := R.prefixSum (2*D+1) k 0 (R.pow_pos _)
    rw [← hn,Nat.add_zero,← g,R.s_zero] at r
    have f := R.digit 1 D (by omega)
    rw [Nat.mul_one,show b+D=2*D+1 by omega,R.small 1 (by omega)] at f
    have := Nat.mul_le_mul_left D hk;omega
  have u : i/N<2*D+1 := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
  have w := R.splitDigit i k
  have m := R.lowDigits k (i%N) (by rw [← hn];exact Nat.mod_lt _ p)
  rw [← hn] at w
  by_cases small : i/N<b
  · rw [R.small _ small] at w;omega
  have e := R.digit 1 (i/N-b) (by omega)
  rw [Nat.mul_one,Nat.add_sub_of_le (by omega),R.small 1 (by omega)] at e
  omega

theorem resetDigit {k w : Nat} (hk : 5≤k) (h : w≤D*k+D) : R.s w ≤ D*(k-3) := by
  have t (j : Nat) (hj : 1≤j) : j+5≤b^j := by
    induction hj with
    | refl => simpa using R.large
    | @step i _ ih =>
      have := Nat.mul_le_mul_left (b^i) R.large
      rw [Nat.pow_succ];omega
  have l := Nat.mul_le_mul_left D (t (k-4) (by omega))
  rw [show k-4+5=k+1 by omega,Nat.mul_succ] at l
  have u := Nat.mul_lt_mul_of_pos_right (by have := R.base;omega : D<b) (R.pow_pos (k-4))
  rw [Nat.mul_comm b,← Nat.pow_succ,show (k-4).succ=k-3 by omega] at u
  exact R.lowDigits _ _ (by omega)

structure Track (k M U : Nat) (v : Nat → Int) : Prop where
  diag : ∀ i<M, 0≤v i → v i<M → v (i+1)+R.s i=(R.F (v i).toNat:Int)+1
  phase : ∀ i≤M, R.EqD (v i) i
  above : ∀ i<M, v i<0 → v (i+1)+R.s i+R.F (-1-v i).toNat=((D*k:Nat):Int)-1
  reset : ∀ i<M, (M:Int)≤v i → 1≤v (i+1) ∧ v (i+1)≤((3*(D*k):Nat):Int)
  tiny : ∀ i<M, (M:Int)≤v i → k=R.k₀ → M=b^k → v (i+1)≤R.H
  lower : ∀ i≤M, -1-(U:Int) ≤ v i
  last : v M≤M

theorem Track.restart {R : Radix} {k M U : Nat} {v : Nat → Int} (h : R.Track k M U v)
    (i : Nat) (hi : i<M) (outside : v i<0 ∨ (M:Int)≤v i) :
    v (i+1)≤((3*(R.D*k):Nat):Int) ∧ (k=R.k₀ → M=R.b^k → v (i+1)≤R.H) := by
  rcases outside with a|a
  · have t := h.above i hi a
    have p := Nat.mul_le_mul_left R.D R.k₀_bounds.2.1
    unfold H
    refine ⟨by omega,?_⟩
    intro hk _
    subst k;omega
  exact ⟨(h.reset i hi a).2,h.tiny i hi a⟩
end ZeroCycle.Short.Radix
