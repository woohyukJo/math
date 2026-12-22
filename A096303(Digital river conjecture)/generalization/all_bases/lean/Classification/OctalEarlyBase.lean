import Classification.OctalNoMiddle
import Classification.OctalEarlyCheck

namespace Classification.Octal.Early
open Ascend Envelope

variable {i x y z T N n : Nat}

/-- Any lower admissible candidate more than 35 below the true
    input is safe by the five-digit bound on its digit sum. -/
theorem bottomBound (le : z≤y) (small : y<32768) (same : z%7=y%7) :
    bottom z≤y+O.s y := by
  have f (m : Nat) (u : Nat) (h : u≤m) :
      Restart.least z m≤z+7*u+dig (z+7*u) := by
    induction m with
    | zero => rw [show u=0 by omega,Restart.least,Nat.mul_zero,Nat.add_zero];omega
    | succ m ih =>
      rw [Restart.least]
      by_cases e : u=m+1
      · subst u;exact Nat.min_le_right _ _
      exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))
  by_cases near : y≤z+35
  · rw [bottom]
    split
    · rw [← digEq z (by omega)]
      exact sameBlock le same (by omega)
    have g := f 5 ((y-z)/7) (by omega)
    rw [show z+7*((y-z)/7)=y by omega,← digEq y small] at g
    exact g
  have g := f 5 0 (by decide)
  rw [Nat.mul_zero,Nat.add_zero,← digEq z (by omega)] at g
  have : O.s z≤35 := O.lowDigits 5 z (by change z<32768;omega)
  rw [bottom,← digEq z (by omega)]
  split <;> omega

theorem sound (size : T≤32768) (time : i+n≤32768)
    (le : z≤x) (g : check T n i (phase 3 0 i x) z=true) :
    ∃ j y, j≤i+n ∧ T≤y ∧ Path 3 i x j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    exact ⟨i,x,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases hit : T≤x
    · exact ⟨i,x,by omega,hit,.refl _ _⟩
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := Restart.round 2 (phase 3 0 i x) i z
    have rounded : v≤x ∧ v%7=x%7 := by unfold v Restart.round phase;omega
    have bound := bottomBound rounded.1 (by omega : x<32768) rounded.2
    have digitValue := digEq i (by omega)
    let y := x+O.s x+3-O.s i
    have step : y+O.s i=x+O.s x+3 := by unfold y;unfold v at bound;omega
    have eq : phase 3 0 (i+1) y=2*phase 3 0 i x%7 := by
      have := residue x
      have := residue i
      unfold phase;omega
    rw [← eq] at more
    obtain ⟨j,w,lim,top,p⟩ := ih (by omega) (by unfold v at bound;omega) more
    exact ⟨j,w,by omega,top,.step step p⟩

/-- The costs at clocks 0, 1 and 2 are strictly below 3.
    All four starting clocks can therefore share the same triple. -/
theorem toThree {i x : Nat} (time : i≤3) (tag : Tagged 1 3 0 i x) :
    ∃ y, Tagged 1 3 0 3 y ∧ Path 3 i x 3 y := by
  by_cases done : i=3
  · subst i;exact ⟨x,tag,.refl _ _⟩
  have d : O.s i=i := O.small i (by change i<8;omega)
  let y := x+O.s x+3-O.s i
  have step : y+O.s i=x+O.s x+3 := by unfold y;omega
  have eq : phase 3 0 (i+1) y=2*phase 3 0 i x%7 := by
    have := residue x
    unfold phase;omega
  have next : Tagged 1 3 0 (i+1) y :=
    (Track.step (Track.start (c:=3) (d:=0) (i:=i) (x:=x)) (Nat.le_of_eq step) eq).tagged tag
  obtain ⟨z,ph,r⟩ := toThree (by omega) next
  exact ⟨z,ph,.step step r⟩
termination_by 3-i
decreasing_by omega

theorem fromTriple (size : T≤32768) (lo : 3≤N) (hi : N≤32768)
    (cert : triple T N=true) (time : i≤3) (tag : Tagged 1 3 0 i x) :
    ∃ j y, j≤N ∧ T≤y ∧ Path 3 i x j y := by
  obtain ⟨v,ph,r⟩ := toThree time tag
  have low : phase 3 0 3 v<7 := Nat.mod_lt _ (by decide)
  have member : phase 3 0 3 v∈[3,5,6] := by
    unfold Tagged octLabel at ph
    simp only [if_true] at ph
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    split at ph <;> first | omega | (split at ph <;> omega)
  rw [triple,List.all_eq_true] at cert
  obtain ⟨j,w,lim,high,p⟩ := sound size (by omega) (Nat.zero_le v) (cert _ member)
  exact ⟨j,w,by omega,high,r.trans p⟩

theorem baseFour {i x : Nat} (time : i≤3) (tag : Tagged 1 3 0 i x) :
    ∃ j y, j≤3*8^3 ∧ 8^4≤y ∧ Path 3 i x j y := by
  obtain ⟨j,y,lim,high,p⟩ := fromTriple (by decide) (by decide) (by decide) testFour time tag
  exact ⟨j,y,by omega,high,p⟩

theorem base {i x : Nat} (time : i≤3) (tag : Tagged 1 3 0 i x) :
    ∃ j y, j≤3*8^4 ∧ 8^5≤y ∧ Path 3 i x j y := by
  obtain ⟨j,y,lim,high,p⟩ := fromTriple (by decide) (by decide) (by decide) testFive time tag
  exact ⟨j,y,by omega,high,p⟩

end Classification.Octal.Early
