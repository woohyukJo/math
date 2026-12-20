import ZeroCycle.Short.Inputs0
import ZeroCycle.Short.Inputs1
import ZeroCycle.Short.Inputs2
import ZeroCycle.Short.Inputs3
import ZeroCycle.Short.Flow
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem checked (d : Nat) (hd : 5≤d) (hu : d≤15) : fcheck d=true ∧ rcheck d=true := by
  rcases (show d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 by omega) with e|e|e|e|e|e|e|e|e|e|e
  · subst d;exact ⟨f5,r5⟩
  · subst d;exact ⟨f6,r6⟩
  · subst d;exact ⟨f7,r7⟩
  · subst d;exact ⟨f8,r8⟩
  · subst d;exact ⟨f9,r9⟩
  · subst d;exact ⟨f10,r10⟩
  · subst d;exact ⟨f11,r11⟩
  · subst d;exact ⟨f12,r12⟩
  · subst d;exact ⟨f13,r13⟩
  · subst d;exact ⟨f14,r14⟩
  · subst d;exact ⟨f15,r15⟩

structure Inputs : Prop where
  start : Walk (fstep D R.H 0 0 false) R.ceiling 0 R.B R.H (R.B+1)
  lag : Walk (fstep D R.H 1 0 true) R.ceiling 0 R.B R.H R.H
  late : Walk (fstep D (D*R.p₀) 1 0 false) R.ceiling R.cutoff R.B (D*R.p₀) R.H
  mid : Walk (middle D) R.ceiling 0 R.B (R.B+1) (R.B+1)
  end0 : Walk (fstep D R.H 0 D false) (2*R.B) 0 R.B R.ceiling R.H
  end1 : Walk (fstep D R.H 0 (D-1) false) (2*R.B) 0 R.B R.ceiling R.H

theorem inputs : R.Inputs := by
  have t := (checked D R.low R.maxD).1
  simp only [fcheck,Bool.and_eq_true,decide_eq_true_eq] at t
  unfold cap entry length ZeroCycle.Short.B at t
  rw [← R.base] at t
  obtain ⟨⟨⟨⟨⟨a,u⟩,v⟩,w⟩,x⟩,y⟩ := t
  have h := R.size
  have h' := R.size
  unfold ceiling H cutoff Radix.B M at h
  exact ⟨scan_ok a (by omega) (by unfold Radix.B;omega),scan_ok u (by omega) (by unfold Radix.B;omega),
    scan_ok v (by omega) (by unfold cutoff Radix.B M;omega),scan_ok w (by omega) (by unfold Radix.B;omega),
    scan_ok x (by omega) (by unfold Radix.B;omega),scan_ok y (by omega) (by unfold Radix.B;omega)⟩

theorem middleWord {l t : Nat} {v : Nat → Nat}
    (tr : R.Part 0 1 l t v) (le : l≤t) (endp : t≤R.B)
    (init : v l≤R.H ∨ l≤D ∧ v l≤R.B+1) :
    v t≤R.ceiling ∧ (t=R.B → v t≤R.B+1) := by
  obtain ⟨f,p,q,r,w⟩ := R.inputs.mid
  have h := R.size
  have aux (i : Nat) (hi : l≤i) (hu : i≤t) : v i≤f i := by
    induction hi with
    | refl =>
      by_cases z : l=0
      · subst l;omega
      have m := w (l-1) (by omega) (by omega)
      rw [show l-1+1=l by omega] at m
      dsimp only [middle,fstep] at m
      have eq : ZeroCycle.Short.B D=R.B := by unfold ZeroCycle.Short.B Radix.B;rw [← R.base]
      rw [eq] at m
      unfold H at init
      split at m <;> omega
    | @step i hi ih =>
      change l≤i at hi
      have a := tr.phase i hi hu
      have st := tr.step i hi hu
      have top := r i (by omega) (by omega)
      rw [show (i:Int)+(1:Nat)+1-(0:Nat)=((i+1+1-0:Nat):Int) by omega] at a
      have z := R.upper_ok a (ih (by omega)) (by omega)
      change v (i+1)≤f (i+1)
      rw [w i (by omega) (by omega)]
      dsimp only [middle,fstep]
      rw [if_neg (by decide : ¬false=true),← R.base,R.ds_eq i (by omega)]
      omega
  have := aux t le (by omega)
  exact ⟨by have := r t (by omega) (by omega);omega,by intro e;subst t;omega⟩
end ZeroCycle.Short.Radix
