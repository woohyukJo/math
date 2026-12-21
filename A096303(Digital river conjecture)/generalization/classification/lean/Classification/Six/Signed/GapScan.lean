import Classification.Six.Signed.Defs

namespace Classification.Six.Signed

/-- A candidate more than 30 below z cannot improve on z itself,
    since every input has at most six base-six digits. -/
private def best (z : Nat) : Nat → Nat
  | 0 => z+dig z
  | n+1 =>
    let v := z-5*(n+1)
    max (best z n) (v+dig v)

private theorem bestBound {x z : Nat} (le : x≤z) (same : x%5=z%5) (small : z≤46655) :
    x+R.s x≤best z 6 := by
  have atIndex (n t : Nat) (ht : t≤n) : z-5*t+dig (z-5*t)≤best z n := by
    induction n with
    | zero => rw [show t=0 by omega,best,Nat.mul_zero,Nat.sub_zero];omega
    | succ n ih =>
      rw [best]
      by_cases eq : t=n+1
      · subst t;exact Nat.le_max_right _ _
      exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
  by_cases close : z≤x+30
  · have g := atIndex 6 ((z-x)/5) (by omega)
    rw [show z-5*((z-x)/5)=x by omega,← digEq x (by omega)] at g
    exact g
  have g := atIndex 6 0 (by decide)
  rw [Nat.mul_zero,Nat.sub_zero] at g
  have : R.s x≤30 := R.lowDigits 6 x (by change x<46656;omega)
  omega

/-- Both origin clocks are even and congruent to one modulo five.
    The ceiling also permits a new start at every intermediate row. -/
private def nextBound (cost : Nat → Nat) (t q v : Nat) :=
  let b := max 3885 v
  best (b-(b+q+4*(1+t))%5) 6+1-cost t

private def scanGap (cost : Nat → Nat) (goal : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,v => decide (max 3885 v≤goal)
  | n+1,t,q,v => decide (v≤46655) &&
      scanGap cost goal n (t+1) (2*q%5) (nextBound cost t q v)

private def checks (cost : Nat → Nat) (N L goal : Nat) :=
  scanGap cost goal N 0 1 L && scanGap cost goal N 0 4 L

private def firstCost (t : Nat) := 1+dig t
private def lastCost (t : Nat) := 30-dig (149-t)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem openCheck : checks firstCost 1296 7275 (7776+110)=true := by
  decide +kernel

private theorem closeCheck : checks lastCost 150 (7776+276) 7275=true := by
  decide +kernel

attribute [local irreducible] scanGap

variable {N L goal t q B i x j y : Nat} {cost : Nat → Nat}

private theorem atTime (pass : checks cost N L goal=true) (time : t≤N)
    (ph : q=side 1 t ∨ q+side 1 t=5) :
    ∃ v, scanGap cost goal (N-t) t q v=true ∧ (t=0 → v=L) := by
  induction t generalizing q with
  | zero =>
    rw [checks,Bool.and_eq_true] at pass
    unfold side at ph
    rw [if_pos (by decide)] at ph
    rcases ph with rfl|e
    · exact ⟨L,pass.1,fun _ => rfl⟩
    rw [show q=4 by omega]
    exact ⟨L,pass.2,fun _ => rfl⟩
  | succ t ih =>
    let prev := 3*q%5
    have ok : (prev=side 1 t ∨ prev+side 1 t=5) ∧ 2*prev%5=q := by
      unfold prev side
      unfold side at ph
      split at ph <;> split <;> omega
    obtain ⟨v,g,_⟩ := ih (by omega) ok.1
    rw [show N-t=N-(t+1)+1 by omega,scanGap,Bool.and_eq_true,ok.2] at g
    exact ⟨_,g.2,by omega⟩

private theorem scanSound (pass : checks cost N L goal=true)
    (even : B%2=0) (origin : B%5=1)
    (fee : ∀ t<N, cost t≤R.s (B+t)) (start : B≤i)
    (time : j≤B+N) (low : x≤L) (entry : i=B ∨ x≤3885)
    (tag : Tagged 1 1 0 i x) (p : Track 1 0 i x j y) :
    ∃ v, scanGap cost goal (N-(j-B)) (j-B) (Six.phase 1 0 j y) v=true ∧ y≤max 3885 v := by
  induction p with
  | start =>
    have ph := tag.2
    unfold side at ph
    rw [show i%2=(i-B)%2 by omega] at ph
    obtain ⟨v,g,h⟩ := atTime (t:=i-B) pass (by omega) ph
    exact ⟨v,g,by omega⟩
  | @step t u z past le update ih =>
    have begun := past.time
    obtain ⟨v,g,h⟩ := ih (by omega)
    rw [show N-(t-B)=N-(t+1-B)+1 by omega,scanGap,Bool.and_eq_true,
      decide_eq_true_eq] at g
    let b := max 3885 v
    let w := b-(b+Six.phase 1 0 t u+4*(1+(t-B)))%5
    have fit : u≤w ∧ u%5=w%5 ∧ w≤46655 := by
      unfold w b Six.phase
      omega
    have a := bestBound fit.1 fit.2.1 fit.2.2
    have c := fee (t-B) (by omega)
    rw [Nat.add_sub_of_le (by omega : B≤t)] at c
    have next : z≤nextBound cost (t-B) (Six.phase 1 0 t u) v := by
      change z≤best w 6+1-cost (t-B)
      omega
    rw [update,show t+1-B=t-B+1 by omega]
    rw [show t+1-B=t-B+1 by omega] at g
    exact ⟨_,g.2,Nat.le_trans next (Nat.le_max_right _ _)⟩

theorem opening {n i x j y : Nat} (hn : 5≤n) (start : 6^n≤i)
    (endAt : j=6^n+1296) (low : x≤7275) (entry : i=6^n ∨ x≤3885)
    (tag : Tagged 1 1 0 i x) (p : Track 1 0 i x j y) : y≤7776+110 := by
  have even : 2 ∣ 6^n := Nat.dvd_trans (by decide : 2 ∣ 6^1)
    (Nat.pow_dvd_pow 6 (by omega))
  have room : 1296≤6^n := R.pow_mono (by omega : 4≤n)
  have fee (t : Nat) (lt : t<1296) : firstCost t≤R.s (6^n+t) := by
    have d : R.s (1*6^n+t)=R.s 1+R.s t := R.prefixSum _ n _ (by change t<6^n;omega)
    rw [Nat.one_mul,R.small 1 (by decide),digEq t (by omega)] at d
    exact Nat.le_of_eq d.symm
  obtain ⟨v,g,h⟩ := scanSound openCheck (Nat.mod_eq_zero_of_dvd even) (power n) fee
    start (by omega) low entry tag p
  rw [show 1296-(j-6^n)=0 by omega,scanGap,decide_eq_true_eq] at g
  omega

theorem closing {n i x y : Nat} (hn : 5≤n) (start : 6^(n+1)≤i+150)
    (low : x≤7776+276) (entry : i+150=6^(n+1) ∨ x≤3885)
    (tag : Tagged 1 1 0 i x) (p : Track 1 0 i x (6^(n+1)) y) : y≤7275 := by
  let B := 6^(n+1)-150
  have even : 2 ∣ 6^(n+1) := Nat.dvd_trans (by decide : 2 ∣ 6^1)
    (Nat.pow_dvd_pow 6 (by omega))
  have := power (n+1)
  have room : 1296≤6^(n+1) := R.pow_mono (by omega : 4≤n+1)
  have endAt : B+150=6^(n+1) := by unfold B;omega
  have fee (t : Nat) (lt : t<150) : lastCost t≤R.s (B+t) := by
    have d : R.s (6^(n+1)-1-(149-t))+R.s (149-t)=5*(n+1) :=
      R.complement _ _ (by change _<6^(n+1);omega)
    rw [show 6^(n+1)-1-(149-t)=B+t by omega,digEq (149-t) (by omega)] at d
    unfold lastCost;omega
  obtain ⟨v,g,h⟩ := scanSound closeCheck (by omega) (by omega) fee
    (by omega) (by omega) low (by omega) tag p
  rw [show 150-(6^(n+1)-B)=0 by omega,scanGap,decide_eq_true_eq] at g
  omega

end Classification.Six.Signed
