import PowerFamily.Paired
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem costReset {k N : Nat} (hk : 7≤k) (hn : N=b^k) (i : Nat) (hi : i≤2*N) :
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

theorem resetDigit {k w : Nat} (hk : 7≤k) (h : w ≤ D*(k+2)) :
    R.s w ≤ D*(k-5) := by
  have g : k+2<b^(k-6) := by
    by_cases z : k=7
    · subst k;rw [show 7-6=1 by decide,Nat.pow_one];exact Nat.lt_of_lt_of_le (by decide : 7+2<17) R.large
    have := R.linearGrowth (k-6) (by omega)
    omega
  have l := R.base
  have r := Nat.mul_le_mul_right (k+2) (by omega : D≤b)
  have a := Nat.mul_lt_mul_of_pos_left (show k+2 < b^(k-6) by omega) R.pos
  rw [Nat.mul_comm b (b^(k-6)),← Nat.pow_succ,show (k-6).succ=k-5 by omega] at a
  exact R.lowDigits _ _ (by omega)

theorem tinyDigit (w : Nat) (h : w≤D*R.k₀) : R.s w+3 ≤ 2*D := by
  have d := R.low
  have l := R.base
  have t := R.k₀_bounds
  have m := Nat.mul_le_mul_right R.k₀ (by omega : D≤b)
  have u : w/b < R.k₀+1 := (Nat.div_lt_iff_lt_mul R.pos).mpr (by
    rw [Nat.succ_mul,Nat.mul_comm R.k₀];omega)
  have := Nat.mod_lt w R.pos
  rw [R.s_div w,R.small (w/b) (by omega)]
  omega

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
    have p := R.Hentry
    unfold p₀ at p
    rw [Nat.mul_add] at p
    refine ⟨by omega,?_⟩
    intro hk _
    subst k;omega
  exact ⟨(h.reset i hi a).2,h.tiny i hi a⟩
end PowerFamily.Radix
