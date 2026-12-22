import Classification.Decimal.Grid.Defs

namespace Classification.Decimal.Grid
open Cell

structure Arrow (c X T Y U Z : Nat) : Prop where
  grow : X<Y
  range : Y<10^5
  begins : T≤Z
  cut : Z<10^5
  price : budget c X T Y Z
  waits : U≤Z ∨ (D.s Y+c≤D.s Z+2 ∧ ∀ t, Z<t → t<U → D.s Y+c≤D.s t+1)

/-- Minimum digit sum on a closed interval. At the first quotient
    only the left endpoint matters. All other quotients can drop
    the final digit. -/
def inspect : Nat → Nat → Nat → Nat → Bool
  | 0,l,u,_ => decide (u<l)
  | n+1,l,u,w =>
    decide (u<l) || (decide (w≤dig l) && inspect n (l/10+1) (u/10) w)

theorem inspectSound {l u w t n : Nat} (hu : u<100000)
    (g : inspect n l u w=true) (lo : l≤t) (hi : t≤u) : w≤D.s t := by
  induction n generalizing l u t with
  | zero => rw [inspect,decide_eq_true_eq] at g;omega
  | succ n ih =>
    rw [inspect,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at g
    obtain ⟨e,r⟩ := g.resolve_left (by omega)
    rw [← digEq l (by omega),show D.s l=D.s (l/10)+l%10 from D.s_div _] at e
    rw [show D.s t=D.s (t/10)+t%10 from D.s_div _]
    by_cases first : t/10=l/10
    · rw [first];omega
    have := ih (by omega) r (by omega : l/10+1≤t/10) (by omega)
    omega

instance {c X T Y Z : Nat} : Decidable (budget c X T Y Z) := by
  unfold budget
  infer_instance

def massTest (c X T Y U Z : Nat) : Bool :=
  decide (X<Y) && decide (Y<10^5) && decide (T≤Z) && decide (Z<10^5) &&
  decide (U≤10^5) && decide (budget c X T Y Z) &&
  (decide (U≤Z) || (decide (dig Y+c≤dig Z+2) && inspect 6 (Z+1) (U-1) (dig Y+c-1)))

theorem checked {c X T Y U Z : Nat} (g : massTest c X T Y U Z=true) :
    Arrow c X T Y U Z := by
  simp only [massTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨lt,lim⟩,beg⟩,cut⟩,upper⟩,price⟩,tail⟩ := g
  refine ⟨lt,lim,beg,cut,price,?_⟩
  rcases tail with le|⟨digit,range⟩
  · exact .inl le
  right
  rw [digEq Y lim,digEq Z cut]
  refine ⟨digit,?_⟩
  intro t lo hi
  have := inspectSound (by omega) range lo (by omega)
  omega

theorem startFour : massTest 4 0 0 200 300 226=true := by decide +kernel

end Classification.Decimal.Grid
