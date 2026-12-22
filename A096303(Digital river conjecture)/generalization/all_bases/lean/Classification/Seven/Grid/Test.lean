import Classification.Seven.Grid.Defs

namespace Classification.Seven.Grid

structure Arrow (X T Y U Z : Nat) : Prop where
  grow : X<Y
  range : Y≤7^6
  begins : T≤Z
  cut : Z<7^6
  waits : U≤Z ∨ (R.s Y+3≤R.s Z+1 ∧ ∀ t, Z<t → t<U → R.s Y+3≤R.s t)
  price : budget X T Y Z

/-- Minimum digit sum on a closed interval. At the first quotient
    only the left endpoint matters. All other quotients can drop
    the final digit. -/
def inspect : Nat → Nat → Nat → Nat → Bool
  | 0,l,u,_ => decide (u<l)
  | n+1,l,u,w =>
    decide (u<l) || (decide (w≤dig l) && inspect n (l/7+1) (u/7) w)

theorem inspectSound {l u w t n : Nat} (hu : u<117649)
    (g : inspect n l u w=true) (lo : l≤t) (hi : t≤u) : w≤R.s t := by
  induction n generalizing l u t with
  | zero => rw [inspect,decide_eq_true_eq] at g;omega
  | succ n ih =>
    rw [inspect,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at g
    obtain ⟨e,r⟩ := g.resolve_left (by omega)
    rw [← digEq l (by omega),show R.s l=R.s (l/7)+l%7 from R.s_div _] at e
    rw [show R.s t=R.s (t/7)+t%7 from R.s_div _]
    by_cases first : t/7=l/7
    · rw [first];omega
    have := ih (by omega) r (by omega : l/7+1≤t/7) (by omega)
    omega

instance {X T Y Z : Nat} : Decidable (budget X T Y Z) := by
  unfold budget
  infer_instance

def massTest (X T Y U Z : Nat) : Bool :=
  decide (X<Y) && decide (Y<7^6) && decide (T≤Z) && decide (Z<7^6) &&
  decide (U≤7^6) && decide (budget X T Y Z) &&
  (decide (U≤Z) || (decide (dig Y+3≤dig Z+1) && inspect 7 (Z+1) (U-1) (dig Y+3)))

theorem checked {X T Y U Z : Nat} (g : massTest X T Y U Z=true) :
    Arrow X T Y U Z := by
  simp only [massTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨lt,lim⟩,beg⟩,cut⟩,upper⟩,price⟩,tail⟩ := g
  refine ⟨lt,Nat.le_of_lt lim,beg,cut,?_,price⟩
  rcases tail with le|⟨digit,range⟩
  · exact .inl le
  right
  rw [digEq Y (by omega),digEq Z (by omega)]
  refine ⟨digit,?_⟩
  intro t lo hi
  have := inspectSound (by omega) range lo (by omega)
  omega

end Classification.Seven.Grid
