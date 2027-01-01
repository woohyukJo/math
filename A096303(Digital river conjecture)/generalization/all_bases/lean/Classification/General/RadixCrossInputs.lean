import Classification.General.RadixCrossSchedule

/-! The scalar and harmonic routes both feed the same price, placement, and classification theorems. The remaining comparison data are per orbit. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u w y F K H E L M R Q U W V N d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

variable {τ : Nat → Nat}

variable {σ : Nat → Nat}

open Mass LinePrice DigitBand
variable {T : Nat} {z : Weight} {rate : Rate} {a : Int}

variable {o : Orbit b} {C : Int} {g e : Nat} {B : Nat → Nat}

theorem scalar (win : Timing.Window b D C g N)
    (peaks : Timing.Peaks o D) (speed : Price.Lines o g) :
    Schedule o D C N (fun i => Timing.span D (Timing.unit o D C i)+2) := by
  refine ⟨win.base,win.order,win.cap,win.margin,win.pos,win.space,fun _ _ => by omega,?_⟩
  intro i fit A _ high
  exact (win.priced peaks speed fit high (Nat.le_refl _) (Nat.le_refl _)).delay

theorem harmonic (hb : 257≤b) (order : D≤C) (cap : C≤↑((b+2)/3:Nat))
    (margin : (Reverse.margin b:Int)≤D+↑(b-1:Nat))
    (pos : 1≤N) (room : N+4≤b) (width : ∀ i<o.groups, 1≤B i)
    (peaks : Timing.Peaks o D) (speed : Price.Lines o g)
    (tests : ∀ i<o.groups, ∃ p, p≤b ∧ Timing.unit o D C i+p≤↑g ∧
      Certificate b (B i) (Timing.size D C N) (Timing.size D C N)
        (Timing.span D (Timing.unit o D C i)) p) : Schedule o D C N B := by
  refine ⟨hb,order,cap,margin,pos,room,width,?_⟩
  intro i fit A low high
  obtain ⟨p,small,cost,test⟩ := tests i fit
  obtain ⟨left,right⟩ := Timing.unit_range o order i
  have bounds : Timing.Floors b D (Timing.unit o D C i) p (o.Group i) := by
    obtain ⟨K,data⟩ := peaks i fit
    obtain ⟨_,_,charge,_⟩ := Physical.Pre.cutPrice_spec
      (fun a => LinePortion.Realizes b a 0 (o.Group i)) D C
    refine ⟨⟨K,data⟩,fun a line => charge a (line.coefficient_lower (by omega) data) line,?_⟩
    exact fun a line => Int.le_trans cost (speed i fit a line)
  exact test.delay (by omega) small (by omega) (by unfold Timing.span;omega)
    (fun _ le => o.rotates i le) bounds (by omega) (by unfold Timing.size Timing.span;omega)

structure Data (o : Orbit b) (D C : Int) (N L g : Nat) (B : Nat → Nat) : Prop where
  time : Schedule o D C N B
  peak : Timing.Peaks o D
  early : Classification.General.Launch.Early b C (Physical.AllPhases o.asRow)
  price : Price.Estimates o L g
  run : Run.Enough o L g N ∨ Run.Blocked o L (Price.marked o L g) N

theorem Data.localData (src : Data o D C N L g B)
    (selected : Heights o (layout b D C B) C L g N e) :
    LocalData o (layout b D C B) C L g N e :=
  ⟨src.time.gate src.peak src.early,fun _ _ => src.time.floor,src.price,
    src.run,src.time.delays L g,selected⟩

def Inputs (b m : Nat) :=
  ∀ o : Orbit b, o.len≤m → ∃ D C N L g B, Data o D C N L g B ∧
    ∀ e, Heights o (layout b D C B) C L g N e

theorem Inputs.localInputs (s : Inputs b m) (e : Nat) : LocalInputs b e m := by
  intro o size
  obtain ⟨_,_,_,_,_,_,localData,all⟩ := s o size
  exact ⟨_,_,_,_,_,localData.localData (all e)⟩

theorem Inputs.classify (s : Inputs b m) (base : 257≤b)
    (eq : b-1=2^k*m) (odd : m%2=1) (e : Nat) : ExactCycles b m e :=
  (s.localInputs e).classify base eq odd
end Crossing

end Classification.General.Radix
