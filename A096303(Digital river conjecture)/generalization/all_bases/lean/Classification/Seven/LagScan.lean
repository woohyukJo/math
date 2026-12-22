import Classification.Seven.LagShift

namespace Classification.Seven
set_option Elab.async false

/-- An earlier candidate beyond the last five representatives is at
    least 30 below z. Its four digits can contribute at most 24. -/
private def lagBest (z : Nat) : Nat → Nat
  | 0 => z+dig z
  | n+1 =>
    let v := z-6*(n+1)
    max (lagBest z n) (v+dig v)

private theorem lagBestBound {x z : Nat} (le : x≤z) (same : x%6=z%6) (small : z≤401) :
    x+R.s x≤lagBest z 4 := by
  have atIndex (n t : Nat) (ht : t≤n) : z-6*t+dig (z-6*t)≤lagBest z n := by
    induction n with
    | zero => rw [show t=0 by omega,lagBest,Nat.mul_zero,Nat.sub_zero];omega
    | succ n ih =>
      rw [lagBest]
      by_cases eq : t=n+1
      · subst t;exact Nat.le_max_right _ _
      exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
  by_cases close : z≤x+24
  · have g := atIndex 4 ((z-x)/6) (by omega)
    rw [show z-6*((z-x)/6)=x by omega,← digEq x (by omega)] at g
    exact g
  have g := atIndex 4 0 (by decide)
  rw [Nat.mul_zero,Nat.sub_zero] at g
  have : R.s x≤24 := R.lowDigits 4 x (by change x<2401;omega)
  omega

private def upd (i q v : Nat) :=
  let b := min (i-1) (max 120 v)
  lagBest (b-(b+1+q+5*(i+1))%6) 4+1-dig i

private def scanLag : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,v => decide (v≤120)
  | n+1,i,q,v => decide (v≤401) && scanLag n (i+1) (2*q%6) (upd i q v)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem lagChecks : scanLag 2401 0 2 120=true ∧ scanLag 2401 0 4 120=true := by
  decide +kernel

attribute [local irreducible] scanLag

variable {i j x y q : Nat}

private theorem lagSuffix (ph : q=2 ∨ q=4) (time : i≤2401) :
    ∃ v, scanLag (2401-i) i q v=true := by
  induction i generalizing q with
  | zero =>
    rcases ph with rfl|rfl
    · exact ⟨120,lagChecks.1⟩
    exact ⟨120,lagChecks.2⟩
  | succ i ih =>
    have ok : (6-q=2 ∨ 6-q=4) ∧ 2*(6-q)%6=q := by omega
    obtain ⟨v,g⟩ := ih ok.1 (by omega)
    rw [show 2401-i=2401-(i+1)+1 by omega,scanLag,Bool.and_eq_true,ok.2] at g
    exact ⟨_,g.2⟩

private theorem roundLag {z u t : Nat} (le : z≤u) (bound : u≤401) :
    let r := u-(u+1+phase 1 0 t z+5*(t+1))%6
    z≤r ∧ z%6=r%6 ∧ r≤401 := by
  intro r
  unfold r phase;omega

theorem lagShort (low : x≤120) (p : Lag i x 2401 y) : y≤120 := by
  suffices follow : ∀ j z, j≤2401 → Lag i x j z →
      ∃ v, scanLag (2401-j) j (phase 1 0 j z) v=true ∧ z≤max 120 v by
    obtain ⟨v,test,le⟩ := follow _ _ (Nat.le_refl _) p
    rw [Nat.sub_self,scanLag,decide_eq_true_eq] at test
    omega
  intro j z time path
  induction path with
  | start tag =>
    obtain ⟨v,g⟩ := lagSuffix tag time
    exact ⟨v,g,by omega⟩
  | @step t z w _ lag le update ih =>
    obtain ⟨v,g,b⟩ := ih (by omega)
    rw [show 2401-t=2401-(t+1)+1 by omega,scanLag,Bool.and_eq_true,decide_eq_true_eq] at g
    let u := min (t-1) (max 120 v)
    let r := u-(u+1+phase 1 0 t z+5*(t+1))%6
    have cut : z≤r ∧ z%6=r%6 ∧ r≤401 := roundLag (by unfold u;omega) (by unfold u;omega)
    have score := lagBestBound cut.1 cut.2.1 cut.2.2
    have raw : w≤upd t (phase 1 0 t z) v := by
      change w≤lagBest r 4+1-dig t
      rw [← digEq t (by omega)];omega
    rw [update]
    exact ⟨_,g.2,Nat.le_trans raw (Nat.le_max_right _ _)⟩

end Classification.Seven
