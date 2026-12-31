import Classification.General.ExitEval

/-! Data for the signed lower comparisons. The check in this file
only concerns the last cell. The two offset lists are retained for
the lower comparison in the preceding cells. -/
namespace Classification.General.ExitEval

structure Job where
  b : Nat
  x : Nat
  ell : Nat
  groups : Nat
  g : Nat
  a : Int
  h : Nat
  e : Nat
  j : Nat
  lift : Nat
  stride : Nat
  entry : List Int
  middle : List Int

def Job.offset (J : Job) (k : Nat) := J.middle[k/J.stride]?.getD 0

def Job.deficit (J : Job) (k : Nat) :=
  ((↑(J.b^3 : Nat) : Int)-1-J.offset k).toNat

def checkPhase (J : Job) (k : Nat) :=
  if (k+J.b^3)%J.groups = J.g then
    decide (J.offset k < ↑(J.b^3 : Nat) ∧
      (J.offset k+J.a-1)%↑(J.b-1) = (↑(2^k*J.x : Nat) : Int)%↑(J.b-1)) &&
      wins J.b J.a J.lift (J.b^3) (J.deficit k)
  else true

def test (J : Job) :=
  decide (J.lift < J.b) && (List.range J.ell).all (checkPhase J)

end Classification.General.ExitEval
