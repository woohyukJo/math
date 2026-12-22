import Classification.Reduction
import Classification.Recovery

namespace Classification.Six
abbrev R := ZeroCycle.Short.radix 6 (by decide) (by decide)

def dig (x : Nat) := x%6+x/6%6+x/36%6+x/216%6+x/1296%6+x/7776%6

theorem digEq (x : Nat) (lt : x<46656) : R.s x=dig x := by
  have f (z : Nat) : R.s z=R.s (z/6)+z%6 := R.s_div _
  rw [f x,f (x/6),f (x/6/6),f (x/6/6/6),f (x/6/6/6/6),f (x/6/6/6/6/6)]
  rw [show x/6/6/6/6/6/6=0 by omega,R.s_zero]
  unfold dig;omega

theorem residue (x : Nat) : x%5=R.s x%5 := by
  obtain ⟨k,g⟩ := R.congrS x
  change x=R.s x+5*k at g;omega

theorem power (m : Nat) : 6^m%5=1 := by
  rw [residue,show R.s (6^m)=1 from R.powSum _]

def phase (c d i x : Nat) := (i+1+d+4*(x+c))%5
def side (a i : Nat) := if i%2=0 then a else 3-a

/-- The current residue up to sign. Label 1 starts on {1,4}
    and label 2 starts on {2,3}. -/
def Tagged (a c d i x : Nat) := (a=1 ∨ a=2) ∧
  (phase c d i x=side a i ∨ phase c d i x+side a i=5)

def Mode (a c : Nat) := (a=1 ∧ (c=1 ∨ c=2)) ∨ (a=2 ∧ (c=2 ∨ c=3))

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

theorem Tagged.step (t : Tagged a c d i x) (eq : phase c d (i+1) y=2*phase c d i x%5) :
    Tagged a c d (i+1) y := by
  obtain ⟨s,l⟩ := t
  refine ⟨s,?_⟩
  rw [eq]
  unfold side at *
  split at l <;> split <;> omega

theorem Tagged.next (t : Tagged a c 0 i x) (eq : y+R.s i=x+R.s x+c) :
    Tagged a c 0 (i+1) y := by
  have := residue i
  have := residue x
  apply t.step
  unfold phase;omega

theorem Path.tag (p : Path c i x j y) (t : Tagged a c 0 i x) : Tagged a c 0 j y := by
  induction p with
  | refl => exact t
  | step eq _ ih => exact ih (t.next eq)

def Reaches36 (c C i x : Nat) :=
  ∃ j y, j≤C+36 ∧ C+36≤y ∧ Path c (C+i) (C+x) j y

structure Boundary (C m : Nat) : Prop where
  order : 2≤m
  align : 6^m ∣ C
  pos : 0<C
  drop : R.s (C-1)+1=R.s C+5*m

def cap (m : Nat) :=
  if m=2 then 10 else if m=3 then 21 else if m≤10 then 63 else
  if m≤12 then 132 else if m≤43 then 263 else 25*m

structure Ceiling (m : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ j, f j≤cap m
  fall : ∀ j, 5*m≤f j+3+R.s j
  stay : ∀ j x, x≤f (j+1) → x+R.s x≤f j+1+R.s j

end Classification.Six
