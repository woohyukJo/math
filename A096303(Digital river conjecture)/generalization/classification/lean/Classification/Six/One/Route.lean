import Classification.Six.One.Data

namespace Classification.Six.One

variable {c i j x y : Nat}

private theorem rotate (i : Nat) :
    code (36-(i+1)%36)=2*code (36-i%36)%5 := by
  have e : ∀ u<36, code (36-(u+1)%36)=2*code (36-u)%5 := by
    have q : (List.range 36).all (fun u =>
        decide (code (36-(u+1)%36)=2*code (36-u)%5))=true := by decide +kernel
    simpa only [List.all_eq_true,List.mem_range,decide_eq_true_eq] using q
  have g := e (i%36) (by omega)
  rwa [show (i%36+1)%36=(i+1)%36 by omega] at g

theorem Mark.next (m : Mark c i x) (eq : y+R.s i=x+R.s x+c) :
    Mark c (i+1) y := by
  have := residue i
  have := residue x
  unfold Mark at *
  rw [rotate,← m]
  unfold phase;omega

/-- Exact paths, indexed at their terminal clock for induction. -/
inductive Route (c i x : Nat) : Nat → Nat → Prop
  | start : Route c i x i x
  | step {j y z} (past : Route c i x j y) (eq : z+R.s j=y+R.s y+c) :
      Route c i x (j+1) z

theorem Route.time (p : Route c i x j y) : i≤j := by
  induction p <;> omega

theorem Route.mark (p : Route c i x j y) (m : Mark c i x) : Mark c j y := by
  induction p with
  | start => exact m
  | step _ eq ih => exact ih.next eq

theorem ofPath (p : Path c i x j y) : Route c i x j y := by
  suffices h : ∀ t u, Route c t u i x → Route c t u j y from h i x .start
  induction p with
  | refl => exact fun _ _ q => q
  | step eq _ ih => exact fun t u q => ih t u (.step q eq)

end Classification.Six.One
