import Classification.Six.Track

namespace Classification.Six.Fast
set_option Elab.async false

/-- An earlier candidate beyond the last five representatives is at
    least 25 below z. Its five digits can contribute at most 25. -/
private def best (z : Nat) : Nat → Nat
  | 0 => z+dig z
  | n+1 =>
    let v := z-5*(n+1)
    max (best z n) (v+dig v)

private theorem bestBound {x z : Nat} (le : x≤z) (same : x%5=z%5) (small : z≤1700) :
    x+R.s x≤best z 4 := by
  have atIndex (n t : Nat) (ht : t≤n) : z-5*t+dig (z-5*t)≤best z n := by
    induction n with
    | zero => rw [show t=0 by omega,best,Nat.mul_zero,Nat.sub_zero];omega
    | succ n ih =>
      rw [best]
      by_cases eq : t=n+1
      · subst t;exact Nat.le_max_right _ _
      exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
  by_cases close : z≤x+20
  · have g := atIndex 4 ((z-x)/5) (by omega)
    rw [show z-5*((z-x)/5)=x by omega,← digEq x (by omega)] at g
    exact g
  have g := atIndex 4 0 (by decide)
  rw [Nat.mul_zero,Nat.sub_zero] at g
  have : R.s x≤25 := R.lowDigits 5 x (by change x<7776;omega)
  omega

private def nextShort (H i q v : Nat) :=
  let t := max H v
  best (t-(t+4+q+4*(i+1))%5) 4+4-dig i

private def scanShort (H V W : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,v => decide (v≤W)
  | n+1,i,q,v => decide (v≤V) && scanShort H V W n (i+1) (2*q%5) (nextShort H i q v)

private def testsShort (N H V W : Nat) :=
  scanShort H V W N 0 2 H && scanShort H V W N 0 3 H

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem shortChecks :
    testsShort 216 110 1346 1325=true ∧ testsShort 2 29 47 47=true := by
  decide +kernel

attribute [local irreducible] scanShort

variable {N H V W i j x y q : Nat}

/-- Multiplication by three reverses the phase doubling modulo five. -/
private theorem suffixShort (check : testsShort N H V W=true)
    (ph : q=side 2 i ∨ q+side 2 i=5) (time : i≤N) :
    ∃ v, scanShort H V W (N-i) i q v=true := by
  induction i generalizing q with
  | zero =>
    rw [testsShort,Bool.and_eq_true] at check
    unfold side at ph
    rw [if_pos (by decide)] at ph
    rcases ph with rfl|eq
    · exact ⟨_,check.1⟩
    rw [show q=3 by omega]
    exact ⟨_,check.2⟩
  | succ i ih =>
    let prev := 3*q%5
    have ok : (prev=side 2 i ∨ prev+side 2 i=5) ∧ 2*prev%5=q := by
      unfold prev side
      unfold side at ph
      split at ph <;> split <;> omega
    obtain ⟨v,g⟩ := ih ok.1 (by omega)
    rw [show N-i=N-(i+1)+1 by omega,scanShort,Bool.and_eq_true,ok.2] at g
    exact ⟨_,g.2⟩

private theorem shortSound (check : testsShort N H V W=true)
    (size : N≤216) (hi : H≤W) (peak : W≤V) (lim : V≤1700) :
    Bound 2 4 0 N H V W := by
  intro i j x y time low tag path
  suffices run : ∃ v, scanShort H V W (N-j) j (phase 4 0 j y) v=true ∧ y≤max H v by
    obtain ⟨v,test,le⟩ := run
    by_cases e : j=N
    · rw [show N-j=0 by omega,scanShort,decide_eq_true_eq] at test
      exact ⟨by omega,by omega⟩
    rw [show N-j=N-(j+1)+1 by omega,scanShort,Bool.and_eq_true,decide_eq_true_eq] at test
    exact ⟨by omega,by omega⟩
  induction path with
  | start =>
    obtain ⟨v,g⟩ := suffixShort check tag.2 time
    exact ⟨v,g,by omega⟩
  | @step t z w _ le upd ih =>
    obtain ⟨v,g,b⟩ := ih (by omega)
    rw [show N-t=N-(t+1)+1 by omega,scanShort,Bool.and_eq_true,decide_eq_true_eq] at g
    let u := max H v
    let r := u-(u+4+phase 4 0 t z+4*(t+1))%5
    have cut : z≤r ∧ z%5=r%5 ∧ r≤1700 := by unfold r u phase;omega
    have score := bestBound cut.1 cut.2.1 cut.2.2
    have raw : w≤nextShort H t (phase 4 0 t z) v := by
      change w≤best r 4+4-dig t
      rw [← digEq t (by omega)];omega
    rw [upd]
    exact ⟨_,g.2,Nat.le_trans raw (Nat.le_max_right _ _)⟩

theorem short : Bound 2 4 0 216 110 1700 1325 := by
  intro i j x y time low tag path
  have b := shortSound shortChecks.1 (by decide) (by decide) (by decide) (by decide)
    time low tag path
  exact ⟨by omega,b.2⟩

theorem extra {i j x y : Nat} (lim : j≤2) (small : x≤29)
    (tag : Tagged 2 4 0 i x) (p : Track 4 0 i x j y) : y≤60 := by
  have b := shortSound shortChecks.2 (by decide) (by decide) (by decide) (by decide)
    lim small tag p
  omega

end Classification.Six.Fast
