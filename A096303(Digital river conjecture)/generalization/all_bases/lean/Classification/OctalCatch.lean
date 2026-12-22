import Classification.OctalPair
namespace Classification.Octal.Speed
open Ascend

def bottom (x : Nat) : Nat → Nat
  | 0 => x+dig x
  | n+1 => min (bottom x n) (x+(n+1)+dig (x+(n+1)))

theorem bottomAt {x n y : Nat} (lo : x≤y) (hi : y≤x+n) :
    bottom x n≤y+dig y := by
  induction n with
  | zero => rw [show y=x by omega,bottom];omega
  | succ n ih =>
    rw [bottom]
    by_cases e : y=x+(n+1)
    · rw [e];exact Nat.min_le_right _ _
    exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))

theorem lowerBound {x y : Nat} (small : x<720) (le : x≤y) :
    bottom x 28≤y+O.s y := by
  by_cases near : y≤x+28
  · rw [digEq _ (by omega)];exact bottomAt le near
  have u := bottomAt (Nat.le_refl x) (by omega : x≤x+28)
  rw [← digEq x (by omega)] at u
  have : O.s x≤28 := O.lowDigits 4 x (by change x<4096;omega)
  omega

/-- Check each lower update, stopping as soon as the line is reached. -/
def check : Nat → Nat → Nat → Bool
  | 0,i,x => decide (8*i≤x)
  | n+1,i,x =>
    decide (8*i≤x) || (decide (dig i≤bottom x 28+8) &&
      check n (i+1) (bottom x 28+8-dig i))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem checks : (List.range 2).all (fun i => check (10-i) i 0)=true ∧
    (List.range 10).all (fun i => check (90-i) i 0)=true := by decide +kernel

variable {i x c n C V : Nat}

theorem sound (hc : 8≤c) (hi : i+n≤90) (room : i+n≤8^V) (div : 8^V ∣ C)
    {z : Nat} (lower : z≤x) (g : check n i z=true) :
    ∃ j y, j≤C+(i+n) ∧ 8*j≤y ∧ Path c (C+i) (8*C+x) j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    exact ⟨C+i,8*C+x,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases high : 8*i≤x
    · exact ⟨C+i,8*C+x,by omega,by omega,.refl _ _⟩
    rw [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at g
    obtain ⟨safe,next⟩ := g.resolve_left (by omega)
    have w := lowerBound (by omega : z<720) lower
    have d := digEq i (by omega)
    let y := x+O.s x+c-O.s i
    have b : bottom z 28+8-dig i≤y := by unfold y;omega
    obtain ⟨j,v,lim,top,path⟩ := ih (by omega) (by omega) b next
    refine ⟨j,v,by omega,top,.step (y:=8*C+y) ?_ path⟩
    have align : 8^(V+1) ∣ 8*C := by rw [Nat.pow_succ'];exact Nat.mul_dvd_mul_left 8 div
    have lt : x<8^(V+1) := by rw [Nat.pow_succ];omega
    rw [prefixDigits div (show i<8^V by omega),prefixDigits align lt,
      show O.s (8*C)=O.s C by
        have e : O.s (8*C+0)=O.s C+0 := O.digit _ _ O.pos
        simpa only [Nat.add_zero] using e]
    unfold y;omega

theorem catchLine (hc : 8≤c) (div : 8^V ∣ C) (room : 90≤8^V) (hi : i≤9) (x : Nat) :
    ∃ j y, j≤C+90 ∧ 8*j≤y ∧ Path c (C+i) (8*C+x) j y := by
  have g := checks.2
  simp only [List.all_eq_true,List.mem_range] at g
  have h := sound hc (by omega) (by omega) div (Nat.zero_le x) (g i (by omega))
  rw [Nat.add_sub_of_le (by omega : i≤90)] at h
  exact h

theorem catchShort (hc : 8≤c) (div : 64 ∣ C) (hi : i≤1) (x : Nat) :
    ∃ j y, j≤C+10 ∧ 8*j≤y ∧ Path c (C+i) (8*C+x) j y := by
  have g := checks.1
  simp only [List.all_eq_true,List.mem_range] at g
  have h := sound (V:=2) hc (by omega) (by omega) div (Nat.zero_le x) (g i (by omega))
  rw [Nat.add_sub_of_le (by omega : i≤10)] at h
  exact h

end Classification.Octal.Speed
