import Classification.General.WordEval

/-! A tail loop with the scale, the ceiling and the two coefficient
parts fixed outside the loop. It is definitionally the same digit
update, with the equivalence for any number of steps proved below. -/
namespace Classification.General.LowerWord.Fast
open PeakWord ExitEval

@[inline] def bill (b M w : Nat) : Nat :=
  if w < M then fast4 b w else
    let u := w-(b-1)
    let v := w-2*(b-1)
    max (max (w+sum5 b w) (u+sum5 b u)) (v+sum5 b v)

def run (b M B plus minus C E R limit : Nat) : Nat → Nat → Nat → Nat
  | 0, _, v => v
  | n+1, t, v =>
    let H := if t ≤ R then M-1 else max (C-1) (M-1-(t+E))
    let w := raiseTo (b-1) H v
    if w < limit then
      run b M B plus minus C E R limit n (t+1)
        (bill b M w + plus - (sum4 b (M-1-t) + minus))
    else B

def enter (b : Nat) (a : Int) (C E R limit n t v : Nat) :=
  run b (b^4) (b^5) (-a).toNat a.toNat C E R limit n t v

/-- Hoisting preserves the evaluator at every clock and entry. -/
theorem run_eq (b : Nat) (a : Int) (C E R limit n t v : Nat) :
    run b (b^4) (b^5) (-a).toNat a.toNat C E R limit n t v =
      walk b a C E R limit n t v := by
  induction n generalizing t v with
  | zero => rfl
  | succ n ih =>
    simp only [run,walk,ih]
    rfl

def accept (J : Job) (limit t v goal : Nat) :=
  let z := enter J.b J.a (J.h*(J.b-1)+J.b/3) (J.e*J.b^2) (J.j*J.b) limit
    (J.b^3) t v
  decide (goal < J.b^5 ∧ z ≤ goal ∧ z%(J.b-1)=goal%(J.b-1))

def firstCell (J : Job) (k : Nat) :=
  accept J (J.b^5) 0 (point J 0 (init J k)) (point J (J.b^3) (J.offset (index J k)))

def middleCell (J : Job) (k : Nat) :=
  accept J (J.b^4) (J.b^3) (point J (J.b^3) (J.offset k))
    (point J (2*J.b^3) (J.offset (index J k)))

def lastCell (J : Job) (k : Nat) :=
  accept J (J.b^5) (J.b^4-J.b^3) (J.deficit k) (point J (J.b^4) (init J (index J k)))

def atPhase (J : Job) (k : Nat) :=
  (if k%J.groups = J.g then firstCell J k else true) &&
  (if k%J.stride = J.g%J.stride then middleCell J k else true) &&
  (if (k+J.b^3)%J.groups = J.g then lastCell J k else true)

def check (J : Job) := (List.range J.ell).all (atPhase J)

theorem accept_eq (J : Job) (limit t v goal : Nat) :
    accept J limit t v goal = LowerWord.accept J limit t v goal := by
  simp only [accept,LowerWord.accept,enter,run_eq]

theorem check_eq (J : Job) : check J = LowerWord.check J := by
  unfold check LowerWord.check
  have eq : atPhase J = LowerWord.atPhase J := by
    funext k
    simp only [atPhase,LowerWord.atPhase,firstCell,LowerWord.firstCell,
      middleCell,LowerWord.middleCell,lastCell,LowerWord.lastCell,accept_eq]
  rw [eq]

end Classification.General.LowerWord.Fast
