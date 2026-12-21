import Classification.Decimal.PairCycle.Sync.Seed

namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track prior sameBlock)

private def digits7 (x : Nat) := dig (x/1000)+dig (x%1000)

private theorem digits7Eq {x : Nat} (hx : x<10^7) : digits7 x=D.s x := by
  have e : D.s x=D.s (x/1000)+D.s (x%1000) := D.splitDigit _ 3
  rw [e,digits7,digEq _ (by omega),digEq _ (by omega)]

/-- In a fixed residue, the maximum can only be at the last
    representative in this thousand or in the preceding thousand. -/
private def best (z : Nat) := max (z+digits7 z) (prior z+digits7 (prior z))

private theorem bestBound {x z : Nat} (le : x≤z) (same : x%9=z%9)
    (small : z<10^7) : x+D.s x≤best z := by
  have low : prior z≤z := Nat.sub_le _ _
  rw [best,digits7Eq small,digits7Eq (by omega : prior z<10^7)]
  by_cases h : x/1000=z/1000
  · exact Nat.le_trans (sameBlock le same h) (Nat.le_max_left _ _)
  by_cases t : x/1000+1=z/1000
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    have prev : prior z=1000*(z/1000)-9+(z%1000)%9 := by unfold prior;omega
    have endBlock : x/1000=prior z/1000 := by rw [prev];omega
    have label : z%9=prior z%9 := by unfold prior;omega
    exact sameBlock (by rw [prev];omega) (same.trans label) endBlock
  have : D.s x≤63 := D.lowDigits 7 _ (by change x<10^7;omega)
  omega

/-- Here u is the complement of the current input clock. -/
private def rounded (u b : Nat) := b-(b+u+(if u%2=0 then 3 else 6))%9

private def update (u b : Nat) := max 40000 (best (rounded u b)+dig u-62)

private def verify : Nat → Nat → Bool
  | 0,b => decide (b≤992911)
  | u+1,b => decide (b<10^7) && verify u (update u b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem terminal : verify 1000 1001330=true := by decide +kernel

attribute [local irreducible] verify

private theorem restart {n b : Nat} (test : verify n b=true) (large : 40000≤b)
    {r : Nat} (le : r≤n) : ∃ v, 40000≤v ∧ verify r v=true := by
  induction n generalizing b with
  | zero => rw [show r=0 by omega];exact ⟨b,large,test⟩
  | succ n ih =>
    by_cases e : r=n+1
    · rw [e];exact ⟨b,large,test⟩
    rw [verify,Bool.and_eq_true] at test
    exact ih test.2 (Nat.le_max_left _ _) (by omega)

private theorem next {m t x y u b : Nat} (hm : 7≤m) (time : t+1+u=10^m) (small : u<1000)
    (tag : Stamp 3 1 0 t x) (le : x≤b) (cap : b<10^7)
    (step : y+D.s t+0≤x+D.s x+1) : y≤update u b := by
  have even : 10^m%2=0 := by
    rw [show 10^m=10*10^(m-1) by rw [← Nat.pow_succ',show (m-1).succ=m by omega]]
    omega
  have := power m
  have good : x≤rounded u b ∧ x%9=rounded u b%9 := by
    have e := tag.2
    unfold Envelope.phase at e
    unfold rounded
    split at e <;> split <;> omega
  have high : rounded u b≤b := Nat.sub_le _ _
  have := bestBound good.1 good.2 (by omega)
  have clock : D.s (10^m-1-u)+D.s u=9*m := D.complement m u (by change u<10^m;omega)
  rw [show 10^m-1-u=t by omega,digEq u (by omega)] at clock
  unfold update;omega

theorem repair {m i x y : Nat} (hm : 7≤m) (lo : 10^m≤i+1000)
    (start : x≤40000 ∨ (i+1000=10^m ∧ x≤1001330))
    (tag : Stamp 3 1 0 i x) (p : Track 1 0 i x (10^m) y) : y+6500≤1000000 := by
  suffices follow : ∀ j z, Track 1 0 i x j z → j≤10^m →
      ∃ b, z≤b ∧ verify (10^m-j) b=true by
    obtain ⟨b,le,g⟩ := follow _ _ p (Nat.le_refl _)
    rw [Nat.sub_self,verify,decide_eq_true_eq] at g
    omega
  intro j z path time
  induction path with
  | start =>
    rcases start with low|⟨eq,low⟩
    · obtain ⟨b,a,g⟩ := restart terminal (by decide) (by omega : 10^m-i≤1000)
      exact ⟨b,by omega,g⟩
    rw [show 10^m-i=1000 by omega]
    exact ⟨_,low,terminal⟩
  | @step t v w past step _ ih =>
    obtain ⟨b,le,g⟩ := ih (by omega)
    have := past.time
    rw [show 10^m-t=10^m-(t+1)+1 by omega,verify,Bool.and_eq_true,decide_eq_true_eq] at g
    exact ⟨_,next hm (by omega) (by omega) (tag.last past) le g.1 step,g.2⟩

end Classification.Decimal.PairCycle.Sync
