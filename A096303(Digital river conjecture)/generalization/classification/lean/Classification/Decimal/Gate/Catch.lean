import Classification.Decimal.Bands
namespace Classification.Decimal.Speed
open Ascend

theorem prefixDigits {n J u : Nat} (div : 10^n ∣ J) (lt : u<10^n) :
    D.s (J+u)=D.s J+D.s u := by
  obtain ⟨q,h⟩ := div
  have g : D.s (q*10^n+0)=D.s q+D.s 0 := D.prefixSum q n 0 (D.pow_pos _)
  rw [D.s_zero,Nat.add_zero,Nat.add_zero] at g
  rw [h,Nat.mul_comm _ q,g];exact D.prefixSum q n _ lt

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

theorem lowerBound {x y : Nat} (small : x<1320) (le : x≤y) :
    bottom x 36≤y+D.s y := by
  by_cases near : y≤x+36
  · rw [digEq _ (by omega)];exact bottomAt le near
  have u := bottomAt (Nat.le_refl x) (by omega : x≤x+36)
  rw [← digEq x (by omega)] at u
  have : D.s x≤36 := D.lowDigits 4 x (by change x<10000;omega)
  omega

/-- Check each lower update, stopping as soon as the line is reached. -/
def check : Nat → Nat → Nat → Bool
  | 0,i,x => decide (10*i≤x)
  | n+1,i,x =>
    decide (10*i≤x) || (decide (dig i≤bottom x 36+10) &&
      check n (i+1) (bottom x 36+10-dig i))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem checks : (List.range 5).all (fun i => check (42-i) i 0)=true ∧
    (List.range 12).all (fun i => check (132-i) i 0)=true := by decide +kernel

variable {i x c n C V : Nat}

theorem sound (hc : 10≤c) (hi : i+n≤132) (room : i+n≤10^V) (div : 10^V ∣ C)
    {z : Nat} (lower : z≤x) (g : check n i z=true) :
    ∃ j y, j≤C+(i+n) ∧ 10*j≤y ∧ Path c (C+i) (10*C+x) j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    exact ⟨C+i,10*C+x,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases high : 10*i≤x
    · exact ⟨C+i,10*C+x,by omega,by omega,.refl _ _⟩
    rw [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at g
    obtain ⟨safe,next⟩ := g.resolve_left (by omega)
    have w := lowerBound (by omega : z<1320) lower
    have d := digEq i (by omega)
    let y := x+D.s x+c-D.s i
    have b : bottom z 36+10-dig i≤y := by unfold y;omega
    obtain ⟨j,v,lim,top,path⟩ := ih (by omega) (by omega) b next
    refine ⟨j,v,by omega,top,.step (y:=10*C+y) ?_ path⟩
    have align : 10^(V+1) ∣ 10*C := by rw [Nat.pow_succ'];exact Nat.mul_dvd_mul_left 10 div
    have lt : x<10^(V+1) := by rw [Nat.pow_succ];omega
    rw [prefixDigits div (show i<10^V by omega),prefixDigits align lt,
      show D.s (10*C)=D.s C by
        have e : D.s (10*C+0)=D.s C+0 := D.digit _ _ D.pos
        simpa only [Nat.add_zero] using e]
    unfold y;omega

theorem catchLine (hc : 10≤c) (div : 10^V ∣ C) (room : 132≤10^V) (hi : i≤11) (x : Nat) :
    ∃ j y, j≤C+132 ∧ 10*j≤y ∧ Path c (C+i) (10*C+x) j y := by
  have g := checks.2
  simp only [List.all_eq_true,List.mem_range] at g
  have h := sound hc (by omega) (by omega) div (Nat.zero_le x) (g i (by omega))
  rw [Nat.add_sub_of_le (by omega : i≤132)] at h
  exact h

theorem catchShort (hc : 10≤c) (div : 100 ∣ C) (hi : i≤4) (x : Nat) :
    ∃ j y, j≤C+42 ∧ 10*j≤y ∧ Path c (C+i) (10*C+x) j y := by
  have g := checks.1
  simp only [List.all_eq_true,List.mem_range] at g
  have h := sound (V:=2) hc (by omega) (by omega) div (Nat.zero_le x) (g i (by omega))
  rw [Nat.add_sub_of_le (by omega : i≤42)] at h
  exact h

end Classification.Decimal.Speed
