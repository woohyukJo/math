import ZeroCycle.Short.Core
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem congrS (x : Nat) : ∃ j : Nat, x=R.s x+D*j := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x=0
    · exact ⟨0,by simp [h,R.s_zero]⟩
    obtain ⟨j,e⟩ := ih (x/b) (Nat.div_lt_self (by omega) R.nontriv)
    refine ⟨x/b+j,?_⟩
    have hd := Nat.div_add_mod x b
    have hm : b*(x/b)=D*(x/b)+x/b := by
      generalize x/b = y
      rw [R.base,Nat.succ_mul]
    rw [R.s_div x,Nat.mul_add]
    omega

theorem nextDigit (x : Nat) : R.s (x+1) ≤ R.s x+1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have h := Nat.mod_lt x R.pos
    have d := Nat.div_add_mod x b
    rw [R.s_div x]
    by_cases r : x%b+1<b
    · rw [show x+1=b*(x/b)+(x%b+1) by omega,R.digit _ _ r,Nat.add_assoc]
      omega
    have := R.large
    have t := ih (x/b) (Nat.div_lt_self (by omega) R.nontriv)
    rw [show x+1=b*(x/b+1)+0 by rw [Nat.mul_succ];omega,R.digit _ _ R.pos]
    omega

theorem addSmall (x y : Nat) : R.s (x+y) ≤ R.s x+y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [← Nat.add_assoc]
    have := R.nextDigit (x+y)
    omega

theorem subadd (x y : Nat) : R.s (x+y) ≤ R.s x+R.s y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases h : x=0
    · simp [h,R.s_zero]
    have a := ih (x/b) (Nat.div_lt_self (by omega) R.nontriv) (y/b)
    have t := Nat.div_add_mod x b
    have u := Nat.div_add_mod y b
    have p := Nat.mod_lt x R.pos
    have q := Nat.mod_lt y R.pos
    have l := R.large
    by_cases e : x%b+y%b<b
    · rw [show x+y=b*(x/b+y/b)+(x%b+y%b) by rw [Nat.mul_add];omega,
        R.digit _ _ e,R.s_div x,R.s_div y]
      omega
    have m := R.nextDigit (x/b+y/b)
    rw [show x+y=b*(x/b+y/b+1)+(x%b+y%b-b) by rw [Nat.mul_succ,Nat.mul_add];omega,
        R.digit _ _ (by omega),R.s_div x,R.s_div y]
    omega

theorem twoDigitNext {x : Nat} (h : x+1<b^2) :
    R.s x+1 ≤ R.s (x+1)+D := by
  have r := Nat.mod_lt x R.pos
  have d := Nat.div_add_mod x b
  have t := R.base
  rw [Nat.pow_two] at h
  by_cases a : x%b+1<b
  · rw [show x+1=b*(x/b)+(x%b+1) by omega,R.digit _ _ a,R.s_div x]
    omega
  have l : x/b+1<b := by
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    rw [Nat.mul_succ]
    omega
  rw [show x+1=b*(x/b+1)+0 by rw [Nat.mul_succ];omega,
    R.digit _ _ R.pos,R.s_div x,R.small (x/b+1) l,R.small (x/b) (by omega)]
  omega

theorem monotoneOne {x : Nat} (h : x+D<b^3) : R.F x ≤ R.F (x+D) := by
  have p := Nat.div_add_mod x b
  have q := Nat.mod_lt x R.pos
  have a := R.base
  unfold F
  rw [R.s_div x]
  by_cases r : x%b=0
  · rw [show x+D=b*(x/b)+D by omega,R.digit _ _ (by omega)]
    omega
  have l : x/b+1<b^2 := by
    have t : b*(x/b+1)<b*b^2 := by
      rw [Nat.mul_succ,Nat.mul_comm b (b^2),← Nat.pow_succ,show Nat.succ 2=3 by rfl]
      omega
    exact Nat.lt_of_mul_lt_mul_left t
  have t := R.twoDigitNext l
  rw [show x+D=b*(x/b+1)+(x%b-1) by rw [Nat.mul_succ];omega,R.digit _ _ (by omega),Nat.mul_succ]
  omega

theorem monotoneMany (x j : Nat) (h : x+D*j < b^3) : R.F x ≤ R.F (x+D*j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at h ⊢
    exact Nat.le_trans (ih (by omega)) (R.monotoneOne h)

end ZeroCycle.Short.Radix
