import Classification.Decimal.Scale

namespace Classification.Decimal

theorem residue (v : Nat) : v%9=D.s v%9 := by
  obtain ⟨k,g⟩ := D.congrS v
  change v=D.s v+9*k at g
  omega

theorem power (h : Nat) : 10^h%9=1 := by
  rw [residue,show D.s (10^h)=1 from D.powSum h]

namespace Ascend

def allowed (c i x : Nat) := decide ((i+1+8*(x+c))%3≠0)

def sum (x : Nat) := x%10+x/10

theorem digit {x : Nat} (small : x<100) : D.s x=sum x := by
  have e : D.s x=D.s (x/10)+x%10 := D.s_div _
  rw [e,D.small (x/10) (by change _<10;omega),sum,Nat.add_comm]

inductive Path (c : Nat) : Nat → Nat → Nat → Nat → Prop
  | refl (i x) : Path c i x i x
  | step {i x y j z : Nat} (eq : y+D.s i=x+D.s x+c) (rest : Path c (i+1) y j z) :
      Path c i x j z

variable {c C i x j y : Nat}

def Reaches100 (c C i x : Nat) :=
  ∃ j y, j≤C+100 ∧ C+100≤y ∧ Path c (C+i) (C+x) j y

def Return (C c limit i x : Nat) :=
  ∃ j y, i<j ∧ j≤C+limit ∧ C≤y ∧ Path c i x j y

theorem Path.order (p : Path c i x j y) : i≤j := by
  induction p with
  | refl => omega
  | step => omega

theorem Path.trans {k z : Nat} (p : Path c i x j y) (q : Path c j y k z) :
    Path c i x k z := by
  induction p with
  | refl => exact q
  | step e _ ih => exact .step e (ih q)

theorem Path.strict (p : Path c i x j y) (chg : x<y) : i<j := by
  cases p with
  | refl => omega
  | step _ rest => exact rest.order

theorem nextPhase (ph : allowed c i x=true) (eq : y+D.s i=x+D.s x+c) :
    allowed c (i+1) y=true := by
  have := residue x
  have := residue i
  simp only [allowed,decide_eq_true_eq] at *
  omega

theorem Path.phase (p : Path c i x j y) (ph : allowed c i x=true) :
    allowed c j y=true := by
  induction p with
  | refl => exact ph
  | step eq _ ih => exact ih (nextPhase ph eq)

end Ascend
end Classification.Decimal
