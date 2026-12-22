import Classification.Seven.Highest

namespace Classification.Seven

/-- Every input to a step is below T. The final output may cross T. -/
inductive Below (c T : Nat) : Nat → Nat → Nat → Nat → Prop
  | refl (i x : Nat) : Below c T i x i x
  | step {i x z j y} (low : x<T) (eq : z+R.s i=x+R.s x+c)
      (rest : Below c T (i+1) z j y) : Below c T i x j y

/-- Use the common origin P−7^4 for both 343-blocks. This makes the
    seven initial suffixes nonnegative and keeps the same prefix until
    the very step that crosses P. -/
private def check (target : Nat) : Nat → Nat → Nat → Bool
  | 0,_,v => decide (v=target)
  | n+1,i,v => decide (v<2401) && decide (dig i≤v+dig v+1) &&
      check target n (i+1) (v+dig v+1-dig i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem checks :
    (check 2405 458 1715 1689=true ∧ check 2405 458 1715 1695=true ∧
     check 2405 458 1715 1701=true) ∧
    (check 2409 500 1715 1687=true ∧ check 2409 500 1715 1693=true ∧
     check 2409 500 1715 1699=true ∧ check 2409 500 1715 1705=true) := by
  decide +kernel

attribute [local irreducible] check

private theorem sound {B i x n y : Nat} (align : 7^4 ∣ B) (time : i+n≤2401)
    (test : check y n i x=true) :
    Below 1 (B+2401) (B+i) (B+x) (B+(i+n)) (B+y) := by
  induction n generalizing i x with
  | zero =>
    rw [check,decide_eq_true_eq] at test
    rw [test];exact .refl _ _
  | succ n ih =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at test
    obtain ⟨⟨small,ok⟩,next⟩ := test
    have clk := rightDigits align (by omega : i<7^4)
    have val := rightDigits align (by omega : x<7^4)
    rw [digEq i (by omega)] at clk
    rw [digEq x (by omega)] at val
    have tail := ih (by omega) next
    rw [show i+1+n=i+n.succ by omega] at tail
    exact .step (by omega) (by omega) tail

theorem last {h I x : Nat} (hh : 7≤h) (eq : I+686=7^h)
    (low : I≤x+28) (high : x+10≤I) (tag : Tagged 1 0 I x) :
    (phase 1 0 I x=2 ∧ Below 1 (7^h) I x (7^h-228) (7^h+4)) ∨
    (phase 1 0 I x=4 ∧ Below 1 (7^h) I x (7^h-186) (7^h+8)) := by
  let B := 7^h-2401
  have align : 7^4 ∣ B :=
    Nat.dvd_sub (Nat.pow_dvd_pow 7 (by omega : 4≤h)) (Nat.dvd_refl _)
  have big : 2401≤7^h := R.pow_mono (by omega : 4≤h)
  have target : B+2401=7^h := by unfold B;omega
  have start : B+1715=I := by omega
  have input : B+(x-B)=x := by omega
  rcases tag with a|b
  · refine .inl ⟨a,?_⟩
    have test : check 2405 458 1715 (x-B)=true := by
      unfold phase at a
      rcases (show x-B=1689 ∨ x-B=1695 ∨ x-B=1701 by omega) with g|g|g
      · rw [g];exact checks.1.1
      · rw [g];exact checks.1.2.1
      rw [g];exact checks.1.2.2
    have p := sound align (by decide) test
    rw [target,start,input,show B+(1715+458)=7^h-228 by omega,
      show B+2405=7^h+4 by omega] at p
    exact p
  refine .inr ⟨b,?_⟩
  have test : check 2409 500 1715 (x-B)=true := by
    unfold phase at b
    rcases (show x-B=1687 ∨ x-B=1693 ∨ x-B=1699 ∨ x-B=1705 by omega) with g|g|g|g
    · rw [g];exact checks.2.1
    · rw [g];exact checks.2.2.1
    · rw [g];exact checks.2.2.2.1
    rw [g];exact checks.2.2.2.2
  have p := sound align (by decide) test
  rw [target,start,input,show B+(1715+500)=7^h-186 by omega,
    show B+2409=7^h+8 by omega] at p
  exact p

end Classification.Seven
