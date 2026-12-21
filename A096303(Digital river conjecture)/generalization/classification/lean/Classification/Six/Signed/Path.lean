import Classification.Six.Signed.Defs

namespace Classification.Six.Signed

/-- An exact segment, read from a larger clock to a smaller one. -/
inductive Path (K e C : Nat) : Nat → Int → Nat → Int → Prop
  | refl (t : Nat) (y : Int) : Path K e C t y t y
  | next {t u : Nat} {y z : Int} (rest : Path K e C t (step K e C (t+1) y) u z) :
      Path K e C (t+1) y u z

variable {K e C t u v : Nat} {x y z : Int}

theorem Path.order (p : Path K e C t x u y) : u≤t := by
  induction p <;> omega

theorem Path.trans (p : Path K e C t x u y) (q : Path K e C u y v z) :
    Path K e C t x v z := by
  induction p with
  | refl => exact q
  | next _ ih => exact .next (ih q)

theorem Path.one (K e C t : Nat) (x : Int) :
    Path K e C (t+1) x t (step K e C (t+1) x) := .next (.refl _ _)

theorem Path.output (p : Path K e C t x u y) : run K e C t x=run K e C u y := by
  induction p with
  | refl => rfl
  | next _ ih => rw [run];exact ih

end Classification.Six.Signed
