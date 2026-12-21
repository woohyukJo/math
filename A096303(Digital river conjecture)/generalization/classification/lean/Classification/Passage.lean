import Classification.Safe

namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)
local notation "b" => R.b
local notation "D" => R.D

variable {h a u i r : Nat} {w : Int}

structure Setup (h a u : Nat) : Prop where
  large : b^R.B≤h
  coeff : a≤2*D
  init : u≤b^h+D*h

theorem twice (s : Setup R h a u) : 2*(D*h+a)≤b^h := by
  obtain ⟨V,lim,t⟩ := R.unphasedExp h s.large
  obtain ⟨f,g⟩ := t 0 (by omega)
  have := g 0
  have := s.coeff
  omega

theorem fits (s : Setup R h a u) : D*h+a≤b^h := by have := twice R s;omega

/-- Leave the current assigned row after zero or one extra step. -/
theorem ready (s : Setup R h a u) (hi : i<b^h) (p : Run R h a u i r w) :
    ∃ r' z, r≤r' ∧ r'≤r+1 ∧ Run R h a u i r' z ∧
      trial R h a i z<(b^h:Nat) := by
  by_cases small : trial R h a i w<(b^h:Nat)
  · exact ⟨r,w,Nat.le_refl _,by omega,p,small⟩
  have ok := (safe R s.large (fits R s) s.init p hi).1
  have big := Int.le_of_not_gt small
  let z := trial R h a i w-(b^h:Nat)
  refine ⟨r+1,z,by omega,Nat.le_refl _,.repeatRow p ok big,?_⟩
  obtain ⟨_,low,ub,val⟩ := repeatSmall R (fits R s) ok big
  change 0≤z at low
  change z<(D*h+a:Nat) at ub
  have g : z<(b^h:Nat) := val.2
  have := R.lowDigits h z.toNat (by omega)
  have := twice R s
  rw [trial,if_pos low]
  omega

theorem visit (s : Setup R h a u) (hi : i<b^h) :
    ∃ r≤i, ∃ w, Run R h a u i r w := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,_,.init⟩
  | succ i ih =>
    obtain ⟨r,hr,w,p⟩ := ih (by omega)
    obtain ⟨r',z,_,lim,t,small⟩ := ready R s (by omega) p
    have ok := (safe R s.large (fits R s) s.init t (by omega)).1
    exact ⟨r',by omega,_,.advance t ok small⟩

/-- An exit recorded with both a first-passage witness and the exact
    physical time. -/
def Exit (h a u n v : Nat) :=
  Gate.Cross R (h+h) (drift R h a) u v ∧
  Radix.iter (R.T (drift R h a)) n u=b^(h+h)+v

theorem lastNegative (s : Setup R h a u) (last : i+1=b^h)
    (p : Run R h a u i r w) (neg : w<0) :
    Exit R h a u (i+r) (-1-w).toNat := by
  constructor
  · cases p with
    | init => have := R.pow_pos R.B; have := s.large;have := R.grows h;omega
    | advance past ok _ => exact earlyCross R (fits R s) past ok last neg
    | repeatRow _ ok big => have := (repeatSmall R (fits R s) ok big).2.1;omega
  rw [runTime R (fits R s) p,pos,last,Nat.pow_add];omega

theorem lastPositive (s : Setup R h a u) (last : i+1=b^h)
    (p : Run R h a u i r w) (posw : 0≤w) (small : trial R h a i w<(b^h:Nat)) :
    Exit R h a u (i+r+1) ((b^h:Nat)-1-trial R h a i w).toNat := by
  have ok := (safe R s.large (fits R s) s.init p (by omega)).1
  refine ⟨lateCross R (fits R s) p ok last posw small,?_⟩
  rw [Radix.iter_add _ (i+r) 1,runTime R (fits R s) p]
  change R.T _ _=_
  rw [step R (fits R s) ok,pos,Nat.succ_mul (i+1),last,Nat.pow_add]
  omega

theorem passage (s : Setup R h a u) :
    ∃ n v, b^h-1≤n ∧ n≤2*b^h ∧ v≤b^h+D*h ∧ Exit R h a u n v := by
  let i := b^h-1
  have hi : i<b^h := by have := R.pow_pos h;unfold i;omega
  have last : i+1=b^h := by unfold i at *;omega
  obtain ⟨r,hr,w,p⟩ := visit R s hi
  obtain ⟨k,z,_,hk,t,small⟩ := ready R s hi p
  by_cases neg : z<0
  · have := (safe R s.large (fits R s) s.init t hi).2
    exact ⟨_,_,by omega,by omega,by omega,lastNegative R s last t neg⟩
  have nonneg : 0≤z := by omega
  refine ⟨i+k+1,_,by omega,by omega,?_,lastPositive R s last t nonneg small⟩
  have := R.lowDigits h i hi
  rw [trial,if_pos nonneg]
  omega

end Classification.Clock
