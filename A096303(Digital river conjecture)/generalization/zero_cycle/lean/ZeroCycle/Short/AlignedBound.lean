import ZeroCycle.Short.Coefficients
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem logBudget (p : Nat) (h : 18≤p) : D*(p+1)≤b^(p/6) := by
  have g (m : Nat) (hm : 2≤m) : 6*(m+2)≤b^m := by
    induction hm with
    | refl => change _≤R.M;have := R.squareLarge;have := R.low;omega
    | @step m _ ih =>
      have := Nat.mul_le_mul_left (b^m) R.large
      rw [Nat.pow_succ];omega
  have z := Nat.mul_le_mul_left b (by have := g (p/6-1) (by omega);omega : p+1 ≤ b^(p/6-1))
  rw [Nat.mul_comm b (b^(p/6-1)),← Nat.pow_succ,show (p/6-1).succ=p/6 by omega] at z
  have := Nat.mul_le_mul_right (p+1) (show D ≤ b by have := R.base;omega)
  omega

theorem narrow (p : Nat) (l : 3≤p) (u : p<18) :
    R.Rev 1 (D*(p+1)) (b^p) true := by
  have a := R.low
  have d := R.squareLarge
  have s := R.Blarge
  have g := R.Llarge
  have t : R.B≤b^p := R.pow_mono l
  by_cases small : D*(p+1)≤R.M
  · exact R.revMono R.revOne.1 (by omega) small (by omega)
  have strict : 3<p := by
    by_cases z : p=3
    · subst p;omega
    omega
  have := R.double strict
  unfold B at s
  by_cases medium : D*(p+1)≤2*R.M
  · exact R.revMono R.revOne.2 (by omega) medium (by unfold B;omega)
  change 6*R.M≤R.B at s
  have e := Nat.mul_le_mul_left D (by omega : p+1≤18)
  have hi : 14≤p := by
    by_cases z : p+1≤14
    · have := Nat.mul_le_mul_left D z;omega
    omega
  have two : R.Rev 2 R.M (b^11) true := by
    apply R.boost (u:=3) (j:=7) (by decide) (by decide) (by decide)
    · omega
    · change D*11+2+2<b^4;omega
    exact R.revMono R.revOne.1 (by omega) (by omega) (by change _≤R.B;omega)
  have q := R.powPivot (C:=1) (H:=D*(p+1)) 3 (by change _≤R.B+R.M;omega) (by omega) two
  exact R.revMono q (by omega) (by omega) (by have := R.double (by omega : 11<p);have := R.pow_mono (by decide : 3≤11);omega)

theorem smallRevStep (p : Nat) (hp : 3 ≤ p)
    (r : R.Rev 1 (D*p) (b^p) true) :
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
      have w : 2*R.B<b^(6*2) := R.double (by decide : 3 < 6*2)
      have := R.Blarge
      exact R.revMono R.revOne.1 (by omega) (Nat.le_refl _) (by omega)
    apply R.smallRevStep _ (by omega)
    have := Nat.mul_le_mul_left D (by omega : p≤p+1)
    by_cases short : p<18
    · exact R.revMono (R.narrow p (by omega) short) (by omega) (by omega) (by omega)
    apply R.revMono (ih (p/6) (by omega) (by omega)) (by omega)
    · have := R.logBudget p (by omega);omega
    have := R.pow_mono (by omega : 6*(p/6)≤p)
    omega

theorem carryAligned (p : Nat) (hp : 3 ≤ p) :
    R.Rev 1 (D*(p+1)) (b^p) true := by
  by_cases h : p<18
  · exact R.narrow p hp h
  apply R.revMono (R.alignedPower (p/6) (by omega)) (by omega) (R.logBudget p (by omega))
  have := R.pow_mono (by omega : 6*(p/6)≤p)
  omega
end ZeroCycle.Short.Radix
