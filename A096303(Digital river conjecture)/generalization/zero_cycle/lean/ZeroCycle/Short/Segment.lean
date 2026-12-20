import ZeroCycle.Short.Words
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem partMiddle {l t j : Nat} {v : Nat → Nat} (hj : j≤D)
    (tr : R.Part 0 (1+j) l t v) (le : l≤t) (endp : t≤R.B)
    (init : v l≤R.H ∨ l=0 ∧ v l≤R.B+1) :
    v t≤R.ceiling ∧ (t=R.B → v t≤R.B+1) := by
  have h := R.size
  have small (i : Nat) (hi : l≤i) (hu : i≤t) (short : i+j≤R.B) :
      v i≤R.ceiling ∧ (i+j=R.B → v i≤R.B+1) := by
    have w := R.middleWord (l:=l+j) (t:=i+j) (v:=fun u => v (u-j))
      ⟨fun u m n => tr.shift.phase u m (by omega),fun u m n => tr.shift.step u m (by omega)⟩
      (by omega) short (by simp only [Nat.add_sub_cancel];omega)
    simp only [Nat.add_sub_cancel] at w
    exact w
  by_cases a : t+j≤R.B
  · have := small t le (by omega) a;omega
  suffices v t≤R.B+1 by omega
  have aux (i : Nat) (l' : l≤i) (u : i≤t) (g : R.B≤i+j) : v i≤R.B+1 := by
    induction l' with
    | refl => omega
    | @step i hi ih =>
      change l≤i at hi
      change R.B≤i+1+j at g
      change v (i+1)≤_
      by_cases win : R.B=i+1+j
      · exact (small (i+1) (by omega) u (by omega)).2 win.symm
      have p : v i≤R.B+1 := by
        exact ih (by omega) (by omega)
      have r := tr.step i hi u
      have c := R.complement 3 i (by change i<R.B;omega)
      change R.s (R.B-1-i)+_=_ at c
      have := R.s_self (R.B-1-i)
      have m : R.s (v i)≤3*D := by
        by_cases low : v i<R.B
        · have := R.lowDigits 3 _ low;omega
        have := R.Blarge
        have := R.squareLarge
        have z := R.prefixSum 1 3 (v i-R.B) (by change _<R.B;omega)
        change R.s (1*R.B+_)=_ at z
        rw [Nat.one_mul,Nat.add_sub_of_le (by omega),R.small 1 R.nontriv] at z
        have := R.s_self (v i-R.B)
        have := R.low
        omega
      unfold F at r
      omega
  exact aux _ le (by omega) (by omega)

theorem partBlock {q e l t : Nat} {v : Nat → Nat} (he : e≤1)
    (hq : e≤q) (high : q≤D)
    (tr : R.Part 0 (q-e) l t v) (le : l≤t) (endp : t≤R.B)
    (init : v l≤R.H ∨ l=0 ∧ e<q ∧ v l≤R.B+1) :
    v t≤2*R.B ∧ (t=R.B → v t≤R.B+1 ∧ (q=D → v t≤R.H)) := by
  have := R.size
  have d := R.low
  by_cases last : q=D
  · have h : Walk (fstep D R.H 0 (q-e) false) (2*R.B) 0 R.B R.ceiling R.H := by
      rcases (show e=0 ∨ e=1 by omega) with a|a
      · rw [last,a,Nat.sub_zero];exact R.inputs.end0
      rw [last,a];exact R.inputs.end1
    by_cases fresh : v l≤R.H
    · have := R.compare tr le endp (by omega) fresh (by omega) (by omega)
        (by simp) (by omega) h
      omega
    have z : l=0 := by omega
    obtain ⟨f,p,u,r,w⟩ := h
    have aux (i : Nat) (hi : l≤i) (hu : i≤t) : v i≤f i := by
      induction hi with
      | refl => subst l;omega
      | @step i hi ih =>
        change l≤i at hi
        have a := tr.phase i hi hu
        have st := tr.step i hi hu
        have lim := r i (by omega) (by omega)
        rw [show (i:Int)+(q-e:Nat)+1-(0:Nat)=((i+(q-e)+1-0:Nat):Int) by omega] at a
        have bnd := R.upper_ok a (ih (by omega)) (by omega)
        change v (i+1)≤f (i+1)
        rw [w _ (by omega) (by omega)]
        dsimp only [fstep]
        rw [if_neg (by decide : ¬false=true),← R.base,R.ds_eq i (by omega)]
        omega
    have := aux t le (by omega)
    have := r t (by omega) (by omega)
    exact ⟨by omega,by intro h;subst t;omega⟩
  by_cases first : q=e
  · rw [first,Nat.sub_self] at tr
    have := R.compare tr le endp (by omega) (by omega) (by omega) (by omega)
      (by simp) (by omega) R.inputs.start
    omega
  rw [show q-e=1+(q-e-1) by omega] at tr
  have := R.partMiddle (by omega) tr le endp (by omega)
  omega
end ZeroCycle.Short.Radix
