import Classification.Seven.Highest

namespace Classification.Seven.Early

/-- Translate only the prefix through the first hit. Digit separation
    is required strictly before the target in each coordinate. -/
theorem lift {c a I B T N i x j y : Nat}
    (clock : ∀ t<T, R.s (I+t)=R.s I+R.s t)
    (space : ∀ v<N, R.s (B+v)=R.s B+R.s v)
    (balance : c+R.s B=a+R.s I) (time : j≤T) (hit : N≤y) (p : Path a i x j y) :
    ∃ t v, t≤I+T ∧ B+N≤v ∧ Path c (I+i) (B+x) t v := by
  induction p with
  | refl => exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | @step i x z j y eq past ih =>
    have := past.order
    by_cases reached : N≤x
    · exact ⟨_,_,by omega,by omega,.refl _ _⟩
    obtain ⟨t,v,lim,high,path⟩ := ih time hit
    refine ⟨t,v,lim,high,.step (y:=B+z) ?_ path⟩
    rw [clock i (by omega),space x (by omega)]
    omega

theorem tagLift {c a I B i x : Nat} (balance : c+R.s B=a+R.s I)
    (tag : Tagged c 0 (I+i) (B+x)) : Tagged a 0 i x := by
  have := residue B
  have := residue I
  unfold Tagged phase at tag ⊢
  omega

private def rounded (i q v : Nat) := v+(i+1+5*(v+3+q))%6

private def score (v : Nat) :=
  min (v+dig v) (min (v+6+dig (v+6)) (min (v+12+dig (v+12)) (v+18+dig (v+18))))

/-- The fifth representative is already 24 above the first, which
    bounds the sum of its four base-seven digits. -/
private theorem scoreBound {v x : Nat} (hi : v<2401) (le : v≤x) (eq : v%6=x%6) :
    score v≤x+R.s x := by
  unfold score
  by_cases far : v+24≤x
  · have : R.s v≤24 := R.lowDigits 4 _ hi
    rw [← digEq v (by omega)];omega
  rw [digEq x (by omega)]
  rcases (show x=v ∨ x=v+6 ∨ x=v+12 ∨ x=v+18 by omega) with rfl|rfl|rfl|rfl <;> omega

private def scan : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,v => decide (2401≤v)
  | n+1,i,q,v =>
    let gain := score (rounded i q v)+3
    decide (2401≤v) || (decide (dig i≤gain) && scan n (i+1) (2*q%6) (gain-dig i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checks : scan 471 2 2 0=true ∧ scan 471 2 4 0=true := by decide +kernel

private theorem sound {n i x v : Nat} (time : i+n≤473)
    (le : v≤x) (g : scan n i (phase 3 0 i x) v=true) :
    ∃ j y, j≤3*343 ∧ 2401≤y ∧ Path 3 i x j y := by
  induction n generalizing i x v with
  | zero =>
    rw [scan,decide_eq_true_eq] at g
    exact ⟨i,x,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases high : 2401≤x
    · exact ⟨i,x,by omega,high,.refl _ _⟩
    simp only [scan,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,later⟩ := g.resolve_left (by omega)
    let z := rounded i (phase 3 0 i x) v
    have cand : z≤x ∧ z%6=x%6 := by unfold z rounded phase;omega
    have b := scoreBound (by omega : z<2401) cand.1 cand.2
    unfold z at b
    have := digEq i (by omega)
    let y := x+R.s x+3-R.s i
    have eq : y+R.s i=x+R.s x+3 := by unfold y;omega
    have upd : phase 3 0 (i+1) y=2*phase 3 0 i x%6 := by
      have := residue x
      have := residue i
      unfold phase;omega
    rw [← upd] at later
    obtain ⟨j,w,lim,hit,path⟩ := ih (by omega) (by unfold y;omega) later
    exact ⟨j,w,lim,hit,.step eq path⟩

theorem base {i x : Nat} (time : i≤2) (tag : Tagged 3 0 i x) :
    ∃ j y, j≤3*343 ∧ 2401≤y ∧ Path 3 i x j y := by
  by_cases atTwo : i=2
  · subst i
    apply sound (by decide : 2+471≤473) (Nat.zero_le _)
    rcases tag with e|e
    · rw [e];exact checks.1
    rw [e];exact checks.2
  have digit : R.s i=i := R.small _ (by change i<7;omega)
  let y := x+R.s x+3-R.s i
  have step : y+R.s i=x+R.s x+3 := by unfold y;omega
  obtain ⟨j,w,lim,hit,path⟩ := base (by omega : i+1≤2) (tag.next step)
  exact ⟨j,w,lim,hit,.step step path⟩
termination_by 2-i
decreasing_by omega

end Classification.Seven.Early
