import Classification.General.RadixTimingOffset
import Classification.General.RadixLocal

/-! A common scalar budget supplies the delays at all prices. For each group the right width is two plus the offset of the first unit line from the peak floor. -/
namespace Classification.General.Radix
namespace Timing

open Mass Mass.Slack DigitBand LinePrice LinePortion Matched

variable {b k j d t w u v N T W G X E P Q M : Nat}
  {A a c slope : Int} {z : Weight} {rate : Rate} {allow : Int → Prop}

open OrderedCharge (Compare)
variable {p s R L K : Nat} {D C : Int}

variable {e g h i : Nat} {o : Orbit b}

def span (D C : Int) := (C-D).toNat
def size (D C : Int) (N : Nat) := span D C+N+1

noncomputable def unit (o : Orbit b) (D C : Int) (i : Nat) :=
  Physical.Pre.cutPrice (fun a => Realizes b a 0 (o.Group i)) D C

noncomputable def plan (o : Orbit b) (D C : Int) : Plan :=
  ⟨fun _ => D,fun j _ => margins b C j,fun _ i => span D (unit o D C i)+2⟩

structure Window (b : Nat) (D C : Int) (g N : Nat) : Prop where
  base : 257≤b
  order : D≤C
  cap : C≤↑((b+2)/3:Nat)
  margin : (Reverse.margin b:Int)≤D+↑(b-1:Nat)
  pos : 1≤N
  space : N+4≤b
  room : size D C N<b
  mass : ∃ z p, p≤b ∧ C+p≤↑g ∧ WeightBounds b z (span D C) p ∧
    Pays b z (size D C N) (span D C)

def Peaks (o : Orbit b) (D : Int) :=
  ∀ i<o.groups, ∃ K, LinearPeak b D K (o.Group i)

theorem unit_range (o : Orbit b) (ord : D≤C) (i : Nat) :
    D≤unit o D C i ∧ unit o D C i≤C := by
  obtain ⟨lo,hi,_⟩ := Physical.Pre.cutPrice_spec (fun a => Realizes b a 0 (o.Group i)) D C
  rw [Int.max_eq_right ord] at hi
  exact ⟨lo,hi⟩

theorem floors (ord : D≤C) (peak : Peaks o D) (speed : Price.Lines o g)
    (le : C+p≤↑g) (fit : i<o.groups) :
    Floors b D (unit o D C i) p (o.Group i) := by
  obtain ⟨_,_,price,_⟩ := Physical.Pre.cutPrice_spec (fun a => Realizes b a 0 (o.Group i)) D C
  obtain ⟨K,data⟩ := peak i fit
  refine ⟨⟨K,data⟩,fun a line => price a (line.coefficient_lower
    (by have := o.base;omega) data) line,?_⟩
  intro c line
  have := (unit_range o ord i).2
  have := speed _ fit _ line;omega

theorem Window.priced (a : Window b D C g N)
    (peak : Peaks o D) (speed : Price.Lines o g) (fit : i<o.groups)
    (price : A≤C+↑(N+1:Nat)) (time : v≤size D C N)
    (entry : w≤span D (unit o D C i)+2) : Priced b A (o.Group i) w v := by
  obtain ⟨z,p,cap,le,data,pay⟩ := a.mass
  have base := a.base
  have large := a.pos
  have top := a.cap
  have ord := a.order
  have small := a.room
  obtain ⟨l,r⟩ := unit_range o ord i
  have short : span D (unit o D C i)≤span D C := by unfold span;omega
  have room : span D C+2<b := by unfold size at *;omega
  have ok := data.bound (A:=A) (j:=size D C N-span D (unit o D C i))
    (by omega) cap (by omega) (by unfold span;omega)
    (floors ord peak speed le fit) (by unfold size span;omega)
  exact ⟨by omega,by omega,z,_,data.valid,ok,
    (pay.smaller data.valid room (by unfold size;omega) short).strict data.valid small
      (by omega) time entry⟩
end Timing

end Classification.General.Radix
