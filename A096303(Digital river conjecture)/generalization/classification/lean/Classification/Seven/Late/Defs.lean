import Classification.Seven.Early.Stage

namespace Classification.Seven.Late

/-- On the original comparison e=1. Translating an interior
    copy by a power of seven gives the negative branch with e=0. -/
def step (n e i : Nat) (v : Int) : Int :=
  if 0≤v then v+R.s v.toNat+2-R.s i
  else v+(6*n:Nat)+1+e-R.s (-1-v).toNat-R.s (i+e)

inductive Run (n e : Nat) : Nat → Int → Nat → Int → Prop
  | refl (i : Nat) (v : Int) : Run n e i v i v
  | next {i j : Nat} {v w : Int} (safe : -((7^n:Nat):Int)≤v)
      (rest : Run n e (i+1) (step n e i v) j w) : Run n e i v j w

variable {n e i j k x y : Nat} {v w z : Int}

theorem Run.order (p : Run n e i v j w) : i≤j := by
  induction p <;> omega

theorem Run.trans (p : Run n e i v j w) (q : Run n e j w k z) :
    Run n e i v k z := by
  induction p with
  | refl => exact q
  | next h _ ih => exact .next h (ih q)

theorem ofPath (n e : Nat) (p : Path 2 i x j y) : Run n e i x j y := by
  induction p with
  | refl => exact .refl _ _
  | @step i x y j z eq _ ih =>
    apply Run.next (by have := Int.ofNat_nonneg (7^n);omega)
    rw [show step n e i x=(y:Int) by rw [step,if_pos (by omega),Int.toNat_ofNat];omega]
    exact ih

def Hit (n e i x : Nat) := ∃ j y : Nat, j≤7^n ∧ 7^n≤y ∧ Run n e i x j y

end Classification.Seven.Late
