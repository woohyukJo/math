import Classification.Reduction
import Classification.Recovery

namespace Classification.Seven
abbrev R := ZeroCycle.Short.radix 7 (by decide) (by decide)

def dig (x : Nat) := x%7+x/7%7+x/49%7+x/343%7+x/2401%7+x/16807%7

theorem digEq (x : Nat) (lt : x<117649) : R.s x=dig x := by
  have f (z : Nat) : R.s z=R.s (z/7)+z%7 := R.s_div _
  rw [f x,f (x/7),f (x/7/7),f (x/7/7/7),f (x/7/7/7/7),f (x/7/7/7/7/7)]
  rw [show x/7/7/7/7/7/7=0 by omega,R.s_zero]
  unfold dig;omega

theorem residue (x : Nat) : x%6=R.s x%6 := by
  obtain ⟨k,g⟩ := R.congrS x
  change x=R.s x+6*k at g;omega

theorem power (m : Nat) : 7^m%6=1 := by
  rw [residue,show R.s (7^m)=1 from R.powSum _]

def phase (c d i x : Nat) := (i+1+d+5*(x+c))%6

def Tagged (c d i x : Nat) := phase c d i x=2 ∨ phase c d i x=4

def Mode (c : Nat) := c=1 ∨ c=2

inductive Path (c : Nat) : Nat → Nat → Nat → Nat → Prop
  | refl (i x : Nat) : Path c i x i x
  | step {i x y j z : Nat} (eq : y+R.s i=x+R.s x+c) (rest : Path c (i+1) y j z) :
      Path c i x j z

variable {a c d i j k x y z : Nat}

theorem Path.order (p : Path c i x j y) : i≤j := by
  induction p with
  | refl => omega
  | step => omega

theorem Path.strict (p : Path c i x j y) (lt : x<y) : i<j := by
  cases p with
  | refl => omega
  | step _ r => have := r.order;omega

theorem Path.trans (p : Path c i x j y) (q : Path c j y k z) : Path c i x k z := by
  induction p with
  | refl => exact q
  | step eq _ ih => exact .step eq (ih q)

theorem Tagged.step (t : Tagged c d i x) (eq : phase c d (i+1) y=2*phase c d i x%6) :
    Tagged c d (i+1) y := by
  unfold Tagged at *
  omega

theorem Tagged.next (t : Tagged c 0 i x) (eq : y+R.s i=x+R.s x+c) :
    Tagged c 0 (i+1) y := by
  have := residue i
  have := residue x
  apply t.step
  unfold phase;omega

theorem Path.tag (p : Path c i x j y) (t : Tagged c 0 i x) : Tagged c 0 j y := by
  induction p with
  | refl => exact t
  | step eq _ ih => exact ih (t.next eq)

def Reaches49 (c C i x : Nat) :=
  ∃ j y, j≤C+49 ∧ C+49≤y ∧ Path c (C+i) (C+x) j y

structure Boundary (C m : Nat) : Prop where
  order : 2≤m
  align : 7^m ∣ C
  pos : 0<C
  drop : R.s (C-1)+1=R.s C+6*m

def cap (m : Nat) :=
  if m=2 then 13 else if m=3 then 27 else if m≤10 then 85 else
  if m≤12 then 175 else if m≤16 then 285 else if m≤60 then 407 else 49*m

structure Ceiling (m : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ j, f j≤cap m
  fall : ∀ j, 6*m≤f j+3+R.s j
  stay : ∀ j x, x≤f (j+1) → x+R.s x≤f j+1+R.s j

end Classification.Seven
