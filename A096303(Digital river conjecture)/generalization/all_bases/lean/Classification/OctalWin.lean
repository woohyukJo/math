import Classification.OctalRestartBase

namespace Classification.Octal.Restart
open Ascend Envelope GateBound

/-- Store the signed height w as X=P+w. At e=0 this is the ordinary
    comparison. At e=1 it represents the signed rule before a repeat. -/
def extra (P e X : Nat) := if X<P then e else 0

def Move (P a e i X Y : Nat) :=
  Y+O.s (i+extra P e X)=X+O.s X+a+extra P e X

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

theorem taggedStep (m : Move P a e i X Y) (tag : Tagged a a 0 i X) :
    Tagged a a 0 (i+1) Y := by
  have := residue (i+extra P e X)
  have := residue X
  unfold Move at m
  have g : phase a 0 (i+1) Y=2*phase a 0 i X%7 := by unfold phase;omega
  unfold Tagged at *
  rw [g]
  exact (table8.stable ⟨_,Nat.mod_lt _ (by decide : 0<7)⟩).trans tag

theorem prefixTag (h a i x : Nat) :
    Tagged a a 0 i (8^h+x) ↔ Tagged a (a+1) 0 i x := by
  have := power h
  have g : phase a 0 i (8^h+x)=phase (a+1) 0 i x := by unfold phase;omega
  unfold Tagged;rw [g]

theorem aboveStep (small : x<8^h) :
    Move (8^h) a e i (8^h+x) (8^h+y) ↔ y+O.s i=x+O.s x+(a+1) := by
  have g := Speed.prefixDigits (Nat.dvd_refl (8^h)) small
  rw [show O.s (8^h)=1 from O.powSum h] at g
  rw [Move,extra,if_neg (by omega),g,Nat.add_zero i];omega

theorem prepend (p : Path (a+1) i x j y) (next : Win (8^h) a e j (8^h+y)) :
    Win (8^h) a e i (8^h+x) := by
  induction p with
  | refl => exact next
  | @step i x v j z eq tail ih =>
    by_cases top : 8^h≤x
    · have := next.time
      have := tail.order
      exact .done (by omega) (by omega)
    exact .step ((aboveStep (by omega)).mpr eq) (ih next)

theorem finish (p : Path (a+1) i x j y) (time : j≤8^h) (top : 8^h≤y) :
    Win (8^h) a e i (8^h+x) :=
  prepend p (.done time (by omega))

theorem moveTrial (m : Move (8^h) a 1 i X Y) (low : X<2*8^h) :
    Clock.trial O h (a+1) i ((X:Int)-(8^h:Nat))=(Y:Int)-(8^h:Nat) := by
  unfold Move extra at m
  rw [Clock.trial]
  by_cases pos : 8^h≤X
  · have g := Speed.prefixDigits (Nat.dvd_refl (8^h)) (show X-8^h<8^h by omega)
    rw [Nat.add_sub_of_le pos,show O.s (8^h)=1 from O.powSum h] at g
    rw [if_neg (by omega),Nat.add_zero i] at m
    rw [if_pos (by omega),show ((X:Int)-(8^h:Nat)).toNat=X-8^h by omega]
    omega
  have g : O.s (8^h-1-X)+O.s X=7*h := O.complement h X (by change X<8^h;omega)
  rw [if_pos (by omega)] at m
  rw [if_neg (by omega),show (-1-((X:Int)-(8^h:Nat))).toNat=8^h-1-X by omega,
    show O.D=7 from rfl]
  omega

theorem toRepeat (p : Win (8^h) a 1 i X) (small : X<2*8^h) :
    UntilRepeat h (a+1) i ((X:Int)-(8^h:Nat)) := by
  induction p with
  | done _ top => omega
  | @step i X Y m next ih =>
    have time : i<8^h := next.time
    have g := moveTrial m small
    by_cases hit : 2*8^h≤Y
    · exact .hit time (by rw [g];omega)
    apply UntilRepeat.more time (by rw [g];omega)
    rw [g];exact ih (by omega)

end Classification.Octal.Restart
