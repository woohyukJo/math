import Classification.General.RadixTimingGate

/-! The scalar-width route needs no separately listed timing sites. Every analytic input other than the selected heights is independent of the drift. -/
namespace Classification.General.Radix
namespace Timing

open Mass Mass.Slack DigitBand LinePrice LinePortion Matched

variable {b k j d t w u v N T W G X E P Q M : Nat}
  {A a c slope : Int} {z : Weight} {rate : Rate} {allow : Int → Prop}

open OrderedCharge (Compare)
variable {p s R L K : Nat} {D C : Int}

variable {e g h i : Nat} {o : Orbit b}

structure Data (o : Orbit b) (D C : Int) (L g N : Nat) : Prop where
  window : Window b D C g N
  peaks : Peaks o D
  early : Classification.General.Launch.Early b C (Physical.AllPhases o.asRow)
  price : Price.Estimates o L g
  run : Run.Enough o L g N ∨ Run.Blocked o L (Price.marked o L g) N

theorem Data.localData (s : Data o D C L g N)
    (selected : Heights o (plan o D C) C L g N e) :
    LocalData o (plan o D C) C L g N e :=
  ⟨s.window.gate s.peaks s.price.lines s.early,fun _ _ => s.window.floor,s.price,
    s.run,s.window.delays s.peaks s.price.lines L,selected⟩

def Inputs (b m : Nat) :=
  ∀ o : Orbit b, o.len≤m → ∃ D C L g N, Data o D C L g N ∧
    ∀ e, Heights o (plan o D C) C L g N e

theorem Inputs.localInputs (s : Inputs b M) (e : Nat) : LocalInputs b e M := by
  intro o short
  obtain ⟨D,C,L,g,N,base,select⟩ := s o short
  exact ⟨_,_,_,_,_,base.localData (select e)⟩

theorem Inputs.classify (s : Inputs b M) (base : 257≤b)
    (eq : b-1=2^k*M) (odd : M%2=1) (e : Nat) : ExactCycles b M e :=
  (s.localInputs e).classify base eq odd
end Timing

end Classification.General.Radix
