import Classification.Seven.Track

namespace Classification.Seven
set_option Elab.async false

/-- An earlier candidate beyond the last five representatives is at
    least 30 below z. Its four digits can contribute at most 24. -/
private def best (z : Nat) : Nat → Nat
  | 0 => z+dig z
  | n+1 =>
    let v := z-6*(n+1)
    max (best z n) (v+dig v)

private theorem bestBound {x z : Nat} (le : x≤z) (same : x%6=z%6) (small : z≤401) :
    x+R.s x≤best z 4 := by
  have atIndex (n t : Nat) (ht : t≤n) : z-6*t+dig (z-6*t)≤best z n := by
    induction n with
    | zero => rw [show t=0 by omega,best,Nat.mul_zero,Nat.sub_zero];omega
    | succ n ih =>
      rw [best]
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

private def forward (c H i q v : Nat) :=
  let t := max H v
  best (t-(t+c+q+5*(i+1))%6) 4+c-dig i

private def scan (c H V W : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,v => decide (v≤W)
  | n+1,i,q,v => decide (v≤V) && scan c H V W n (i+1) (2*q%6) (forward c H i q v)

private def tests (c N H V W : Nat) :=
  scan c H V W N 0 2 H && scan c H V W N 0 4 H

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem checks :
    tests 0 2401 120 400 102=true ∧ tests 1 343 54 401 333=true := by
  decide +kernel

attribute [local irreducible] scan

variable {c d N H V W i j x y q : Nat}

/-- Doubling interchanges the two allowed residues. -/
private theorem scanSuffix (check : tests c N H V W=true)
    (ph : q=2 ∨ q=4) (time : i≤N) :
    ∃ v, scan c H V W (N-i) i q v=true := by
  induction i generalizing q with
  | zero =>
    rw [tests,Bool.and_eq_true] at check
    rcases ph with rfl|rfl
    · exact ⟨_,check.1⟩
    exact ⟨_,check.2⟩
  | succ i ih =>
    have ok : (6-q=2 ∨ 6-q=4) ∧ 2*(6-q)%6=q := by omega
    obtain ⟨v,g⟩ := ih ok.1 (by omega)
    rw [show N-i=N-(i+1)+1 by omega,scan,Bool.and_eq_true,ok.2] at g
    exact ⟨_,g.2⟩

private theorem scanSound (check : tests c N H V W=true)
    (size : N≤2401) (hi : H≤V) (peak : W≤V) (lim : V≤401)
    (time : j≤N) (low : x≤H) (tag : Tagged c 0 i x) (path : Track c 0 i x j y) :
    y≤V ∧ (j=N → i<j → y≤W) := by
  suffices run : ∃ v, scan c H V W (N-j) j (phase c 0 j y) v=true ∧ y≤max H v ∧
      (i<j → y≤v) by
    obtain ⟨v,test,le,raw⟩ := run
    by_cases e : j=N
    · rw [show N-j=0 by omega,scan,decide_eq_true_eq] at test
      exact ⟨by omega,fun _ lt => Nat.le_trans (raw lt) test⟩
    rw [show N-j=N-(j+1)+1 by omega,scan,Bool.and_eq_true,decide_eq_true_eq] at test
    exact ⟨by omega,by omega⟩
  induction path with
  | start =>
    obtain ⟨v,g⟩ := scanSuffix check tag time
    exact ⟨v,g,by omega,by omega⟩
  | @step t z w _ le upd ih =>
    obtain ⟨v,g,b,_⟩ := ih (by omega)
    rw [show N-t=N-(t+1)+1 by omega,scan,Bool.and_eq_true,decide_eq_true_eq] at g
    let u := max H v
    let r := u-(u+c+phase c 0 t z+5*(t+1))%6
    have cut : z≤r ∧ z%6=r%6 ∧ r≤401 := by unfold r u phase;omega
    have score := bestBound cut.1 cut.2.1 cut.2.2
    have raw : w≤forward c H t (phase c 0 t z) v := by
      change w≤best r 4+c-dig t
      rw [← digEq t (by omega)];omega
    rw [upd]
    exact ⟨_,g.2,Nat.le_trans raw (Nat.le_max_right _ _),fun _ => raw⟩

theorem shiftPhase (le : d%6≤x) :
    phase c d i x=phase c 0 i (x-d%6) := by
  unfold phase;omega

theorem shiftPath (hc : c≤1) (p : Track c d i x j y) (last : d%6≤y) :
    d%6≤x ∧ Track c 0 i (x-d%6) j (y-d%6) := by
  induction p with
  | start => exact ⟨last,.start⟩
  | @step t v w prev le e ih =>
    have below : d%6≤d := Nat.mod_le _ _
    have input : d%6≤v := by have := R.s_self v;omega
    have digits := R.addSmall (v-d%6) (d%6)
    rw [Nat.sub_add_cancel input] at digits
    obtain ⟨bound,path⟩ := ih input
    rw [shiftPhase last,shiftPhase input] at e
    exact ⟨bound,.step path (by omega) e⟩

theorem weak (d : Nat) : Bound 0 d 2401 120 411 120 := by
  intro i j x y time low tag path
  by_cases tiny : y<d%6
  · omega
  have order := path.time
  by_cases same : j=i
  · rw [path.same same];omega
  obtain ⟨le,q⟩ := shiftPath (by decide : 0≤1) path (by omega)
  unfold Tagged at tag
  rw [shiftPhase le] at tag
  have b := scanSound checks.1 (by decide) (by decide) (by decide) (by decide)
    time (by omega) tag q
  exact ⟨by omega,fun last => by have := b.2 last (by omega);omega⟩

theorem short : Bound 1 0 343 54 401 333 := by
  intro i j x y time low tag path
  have b := scanSound checks.2 (by decide) (by decide) (by decide) (by decide)
    time low tag path
  refine ⟨b.1,?_⟩
  intro last
  by_cases lt : i<j
  · exact b.2 last lt
  have := path.time
  rw [path.same (by omega)];omega

end Classification.Seven
