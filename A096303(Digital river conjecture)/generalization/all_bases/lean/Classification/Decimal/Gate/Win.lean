import Classification.Decimal.Gate.Base
import Classification.Decimal.Gate.Pair

namespace Classification.Decimal.Restart
open Ascend Envelope

/-- Store the signed height w as X=P+w. At e=0 this is the ordinary
    comparison. At e=1 it represents the signed rule before a repeat. -/
def extra (P e X : Nat) := if X<P then e else 0

def Move (P a e i X Y : Nat) :=
  Y+D.s (i+extra P e X)=X+D.s X+a+extra P e X

inductive Win (P a e : Nat) : Nat → Nat → Prop
  | done {i X} (time : i≤P) (high : 2*P≤X) : Win P a e i X
  | step {i X Y} (eq : Move P a e i X Y) (next : Win P a e (i+1) Y) : Win P a e i X

variable {P a e h i j x y X Y : Nat}

theorem Win.time (p : Win P a e i X) : i≤P := by
  induction p with
  | done t _ => exact t
  | step => omega

theorem Win.plain (p : Win P a 0 i X) :
    ∃ j Y, j≤P ∧ 2*P≤Y ∧ Path a i X j Y := by
  induction p with
  | done t g => exact ⟨_,_,t,g,.refl _ _⟩
  | step m _ ih =>
    obtain ⟨j,Z,t,top,q⟩ := ih
    simp only [Move,extra,ite_self,Nat.add_zero] at m
    exact ⟨j,Z,t,top,.step m q⟩

theorem taggedStep (m : Move P a e i X Y) (tag : Tagged a 0 i X) :
    Tagged a 0 (i+1) Y := by
  have := residue (i+extra P e X)
  have := residue X
  unfold Move at m
  have g : phase a 0 (i+1) Y=2*phase a 0 i X%9 := by unfold phase;omega
  unfold Tagged at *
  rw [g]
  have : phase a 0 i X<9 := Nat.mod_lt _ (by decide)
  omega

theorem prefixTag (h a i x : Nat) :
    Tagged a 0 i (10^h+x) ↔ Tagged (a+1) 0 i x := by
  have := power h
  have g : phase a 0 i (10^h+x)=phase (a+1) 0 i x := by unfold phase;omega
  unfold Tagged;rw [g]

theorem aboveStep (small : x<10^h) :
    Move (10^h) a e i (10^h+x) (10^h+y) ↔ y+D.s i=x+D.s x+(a+1) := by
  have g := Speed.prefixDigits (Nat.dvd_refl (10^h)) small
  rw [show D.s (10^h)=1 from D.powSum h] at g
  rw [Move,extra,if_neg (by omega),g,Nat.add_zero i];omega

theorem prepend (p : Path (a+1) i x j y) (next : Win (10^h) a e j (10^h+y)) :
    Win (10^h) a e i (10^h+x) := by
  induction p with
  | refl => exact next
  | @step i x v j z eq tail ih =>
    by_cases top : 10^h≤x
    · have := next.time
      have := tail.order
      exact .done (by omega) (by omega)
    exact .step ((aboveStep (by omega)).mpr eq) (ih next)

theorem finish (p : Path (a+1) i x j y) (time : j≤10^h) (top : 10^h≤y) :
    Win (10^h) a e i (10^h+x) :=
  prepend p (.done time (by omega))


end Classification.Decimal.Restart
