import Classification.OctalAfterBurst
import Classification.OctalRestartCheck

namespace Classification.Octal.Restart
open Ascend Envelope

variable {a c q i x y n z : Nat}

theorem leastBound (small : z≤582) (le : z≤y) (same : z%7=y%7) :
    least z 4≤y+O.s y := by
  have f (n : Nat) (u : Nat) (h : u≤n) : least z n≤z+7*u+dig (z+7*u) := by
    induction n with
    | zero => rw [show u=0 by omega,least,Nat.mul_zero,Nat.add_zero];omega
    | succ n ih =>
      rw [least]
      by_cases e : u=n+1
      · subst u;exact Nat.min_le_right _ _
      exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))
  by_cases near : y≤z+28
  · have g := f 4 ((y-z)/7) (by omega)
    rw [show z+7*((y-z)/7)=y by omega,← digEq y (by omega)] at g
    exact g
  have g := f 4 0 (by decide)
  rw [Nat.mul_zero,Nat.add_zero,← digEq z (by omega)] at g
  have : O.s z≤28 := O.lowDigits 4 z (by change z<4096;omega)
  omega

theorem ready (ha : a=1 ∨ a=2) (hi : i≤545) (top : target i≤x)
    (ph : Tagged a (a+1) 0 i x) :
    ∃ j y, j≤4096 ∧ 4096≤y ∧ Path (a+1) i x j y := by
  have base : Case a (a+1) := ⟨ha,.inr rfl⟩
  have g : Ready (target i) i x :=
    ⟨Nat.dvd_mul_right _ _,top,.inl (by unfold target;omega)⟩
  exact fromReady base (by decide) (by omega) g ((label base).mpr ph)

theorem sound (ha : a=1 ∨ a=2) (time : i+n≤545)
    (le : z≤x) (ph : Tagged a (a+1) 0 i x)
    (g : check a n i (phase (a+1) 0 i x) z=true) :
    ∃ j y, j≤4096 ∧ 4096≤y ∧ Path (a+1) i x j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    exact ready ha (by omega) (by omega) ph
  | succ n ih =>
    by_cases hit : target i≤x
    · exact ready ha (by omega) hit ph
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := round a (phase (a+1) 0 i x) i z
    have rounded : v≤x ∧ v%7=x%7 := by unfold v round phase;omega
    have small : v≤582 := by unfold target at hit;omega
    have bound := leastBound small rounded.1 rounded.2
    have digitValue := digEq i (by omega)
    let y := x+O.s x+a+1-O.s i
    have step : y+O.s i=x+O.s x+(a+1) := by unfold y;unfold v at bound;omega
    have eq : phase (a+1) 0 (i+1) y=2*phase (a+1) 0 i x%7 := by
      have := residue x
      have := residue i
      unfold phase;omega
    have py : Tagged a (a+1) 0 (i+1) y :=
      (Track.step (Track.start (c:=a+1) (d:=0) (i:=i) (x:=x)) (Nat.le_of_eq step) eq).tagged ph
    rw [← eq] at more
    obtain ⟨j,w,lim,top,p⟩ := ih (by omega) (by unfold v at bound;omega) py more
    exact ⟨j,w,lim,top,.step step p⟩

theorem base (ha : a=1 ∨ a=2) (time : i=64 ∨ i=65) (ph : Tagged a (a+1) 0 i x) :
    ∃ j y, j≤4096 ∧ 4096≤y ∧ Path (a+1) i x j y := by
  have g : table a=true := by
    rcases ha with rfl|rfl
    · exact checked.1
    exact checked.2
  simp only [table,List.all_eq_true] at g
  have test := g i (by simp only [List.mem_cons,List.not_mem_nil,or_false];exact time)
  have low : phase (a+1) 0 i x<7 := Nat.mod_lt _ (by decide)
  apply sound ha (n:=545-i) (by omega) (Nat.zero_le x) ph
  apply test
  unfold Tagged octLabel at ph
  by_cases e : a=1
  · rw [if_pos e] at ph ⊢
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    split at ph <;> first | omega | (split at ph <;> omega)
  rw [if_neg e] at ph ⊢
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  split at ph <;> first | omega | (split at ph <;> omega)

end Classification.Octal.Restart
