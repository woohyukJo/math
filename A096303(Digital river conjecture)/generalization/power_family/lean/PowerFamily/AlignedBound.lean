import PowerFamily.Coefficients
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem logBudget (p : Nat) (h : R.M<D*(p+1)) :
    18 ≤ p ∧ D*(p+1) ≤ b^(p/6) := by
  have d := R.low
  have m := R.square
  have lt : D*(D+2)<D*(p+1) := by rw [Nat.mul_add];omega
  have := Nat.lt_of_mul_lt_mul_left lt
  have big := R.linearGrowth (p/6-1) (by omega)
  have z := Nat.mul_le_mul_left b (by omega : p+1 ≤ b^(p/6-1))
  rw [Nat.mul_comm b (b^(p/6-1)),← Nat.pow_succ,show (p/6-1).succ=p/6 by omega] at z
  have := Nat.mul_le_mul_right (p+1) (show D ≤ b by have := R.base;omega)
  omega

theorem smallRevStep (p : Nat) (hp : 3 ≤ p)
    (r : R.Rev 1 (D*p) (2*b^p) true) :
    R.Rev 1 (b^p) (b^(6*p)) true := by
  have s : R.Rev 0 (b^p) (b^(p+1)) true := by
    have t := R.powPivot (C:=0) (H := b^p) p (by omega : b^p≤b^p+D*p) (by omega) r
    apply R.revMono t (by omega) (by omega)
    have := Nat.mul_le_mul_left (b^p) R.large
    rw [Nat.pow_succ]
    omega
  let j := 2*(p+1)+1
  have l := R.low
  apply R.boost (u:=p+1) (j:=j) (by omega) (by unfold j;omega) (by unfold j;omega)
  · unfold j
    rw [Nat.mul_succ D (2*(p+1)),Nat.mul_left_comm D 2]
    omega
  · have e := R.linearGrowth p (by omega)
    have q := R.scaledGrowth (by omega : 0<p) (by omega : 6*p<b^p)
    have := R.pow_mono (by unfold j;omega : p+1≤6*p-j)
    omega
  exact s

theorem alignedPower (p : Nat) (hp : 2 ≤ p) : R.Rev 1 (b^p) (b^(6*p)) true := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    have d := R.squareLarge
    by_cases e : p=2
    · subst p
      have w : 2*R.M<b^(6*2) := R.double (by decide : 2 < 6*2)
      exact R.revMono R.revOne (by omega) (Nat.le_refl _) (by omega)
    apply R.smallRevStep _ (by omega)
    by_cases l : D*p ≤ R.M
    · have w : R.M ≤ b^p := R.pow_mono hp
      exact R.revMono R.revOne (by omega) l (by omega)
    have g := R.logBudget p (by rw [Nat.mul_succ];omega)
    apply R.revMono (ih (p/6) (by omega) (by omega)) (by omega)
    · have a := g.2
      rw [Nat.mul_succ] at a
      omega
    have := R.pow_mono (by omega : 6*(p/6)≤p)
    omega

theorem carryAligned (p : Nat) (hp : 2 ≤ p) :
    R.Rev 1 (D*(p+1)) (2*b^p) true := by
  by_cases l : D*(p+1) ≤ R.M
  · have w : R.M ≤ b^p := R.pow_mono hp
    have d := R.squareLarge
    exact R.revMono R.revOne (by omega) l (by omega)
  have g := R.logBudget p (by omega)
  apply R.revMono (R.alignedPower (p/6) (by omega)) (by omega) g.2
  have := R.pow_mono (by omega : 6*(p/6)≤p)
  omega

end PowerFamily.Radix
