import Classification.General.RadixRecover

/-! A single set of sufficient estimates for a nonzero orbit. All remaining obligations are on local comparison paths and on digit sums. The drift and both initial river values have disappeared. -/
namespace Classification.General.Radix

variable {b m e g L N : Nat} {d C : Int} {o : Orbit b} {B : Nat → Nat}

structure Evidence (o : Orbit b) (d C : Int) (N L g : Nat) (B : Nat → Nat) : Prop where
  schedule : Crossing.Schedule o d C N B
  run : Run.Enough o L g N ∨ Run.Blocked o L (Price.marked o L g) N
  top : Top o L
  speed : 6≤g ∧ g≤L+3 ∧ C+6≤↑g
  span : Wide.Span b (↑(L+3:Nat)) d
  peaks : Timing.Peaks o d
  lines : Price.Lines o g
  early : Classification.General.Launch.Early b C (Physical.AllPhases o.asRow)
  delay : ∀ i<o.groups, PreTerminal.Delay b (Price.fee o L g i) (o.Group (Price.next o i))
  safety : ∀ i<o.groups, Price.Miss o L g i →
    SafeFrom b (Price.fee o L g i) (o.Group (Price.next o i))
  cells : ∀ i<o.groups, Price.Miss o L g i → CellBound b (Price.fee o L g i)
  transfer : ∀ i<o.groups, let f := Price.fee o L g i
    Price.Miss o L g i → Price.First o (Price.next o i) f →
    ¬FullLast o i f → ∀ K U H P, Marks o i f d K U H P → Hit P →
    PreMesh.Words b f (o.Group (Price.next o i)) → Second o i f
  release : Observation.Select o C d B L g N

namespace Evidence
variable (src : Evidence o d C N L g B)
include src

theorem bounds : Observation.Bounds o C d L g :=
  ⟨src.schedule.base,src.top,src.speed.1,src.speed.2.1,src.schedule.order,src.speed.2.2,
    src.span,src.peaks,src.lines,fun i hi _ => src.delay i hi⟩

theorem prices : Price.Estimates o L g := by
  refine ⟨src.schedule.base,src.speed.1,src.top,src.lines,?_⟩
  intro i small miss first
  have hi := miss.cap src.schedule.base src.top
  have low := (Price.spec src.lines i L).1
  have := src.schedule.order
  have := src.speed.2.2
  have band := src.span
  obtain ⟨K,peak⟩ := src.peaks (Price.next o i) (Nat.mod_lt _ o.positive)
  refine ⟨d,K,by omega,by unfold Wide.Span at *;omega,peak,src.delay i small,
    src.safety i small miss,src.cells i small miss,?_⟩
  intro no U H P marks hit words
  exact src.transfer i small miss first no K U H P marks hit words

theorem result :
    Crossing.Data o d C N L g B ∧ Heights o (Crossing.layout b d C B) C L g N 0 :=
  ⟨⟨src.schedule,src.peaks,src.early,src.prices,src.run⟩,
   src.release.heights src.bounds src.schedule.space 0⟩
end Evidence

def PerOrbit (b m : Nat) :=
  ∀ o : Orbit b, o.len≤m → ∃ d C N L g B, Evidence o d C N L g B

theorem PerOrbit.inputs (src : PerOrbit b m) : BaseInputs b m := by
  intro o fit
  obtain ⟨_,_,_,_,_,_,data⟩ := src o fit
  exact ⟨_,_,_,_,_,_,data.result⟩

theorem PerOrbit.classify {a : Nat} (src : PerOrbit b m) (base : 257≤b)
    (eq : b-1=2^a*m) (odd : m%2=1) (e : Nat) : ExactCycles b m e :=
  src.inputs.classify base eq odd e

/-- The remaining proof obligation. No evaluation of this proposition
is postulated, and no instance of it is declared here. -/
def Remaining := ∀ b a m, 257≤b → b-1=2^a*m → m%2=1 → 1<m → PerOrbit b m

end Classification.General.Radix
