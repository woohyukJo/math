import Classification.Six.Highest

namespace Classification.Six.Fast

/-- An ordinary path up to a first crossing. Only the final position
    may be at or above T. -/
inductive Below (c T : Nat) : Nat → Nat → Nat → Nat → Prop
  | refl (i x : Nat) : Below c T i x i x
  | step {i x z j y} (low : x<T) (eq : z+R.s i=x+R.s x+c)
      (rest : Below c T (i+1) z j y) : Below c T i x j y

end Classification.Six.Fast
