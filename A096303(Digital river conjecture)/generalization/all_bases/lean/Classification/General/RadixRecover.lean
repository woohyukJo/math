import Classification.General.RadixLocate

/-! Remove the incoming path from the height-selection test. It suffices to recover a signed launch from the interior of a leading clock cell. -/
namespace Classification.General.Radix
namespace Observation

open Matched PreObserve LinePortion Physical.Pre

variable {b i j k h L U g T N M e m R₀ f q w p : Nat} {C A d : Int} {allow : Int → Prop}
  {o : Orbit b} {B : Nat → Nat}

structure Bounds (o : Orbit b) (C d : Int) (L g : Nat) : Prop where
  base : 257≤b
  top : Top o L
  floor : 6≤g
  small : g≤L+3
  order : d≤C
  gap : C+6≤↑g
  span : Wide.Span b (↑(L+3:Nat)) d
  peaks : Timing.Peaks o d
  lines : Price.Lines o g
  late : ∀ i<o.groups, Fast b (Price.fee o L g i) (o.Group (Price.next o i)) →
    PreTerminal.Delay b (Price.fee o L g i) (o.Group (Price.next o i))

theorem Bounds.each (src : Bounds o C d L g) (fit : i<o.groups)
    (pass : Fast b (Price.fee o L g i) (o.Group (Price.next o i))) :
    ∃ H, ∀ h≥H, Located o (Price.next o i) h C d := by
  let P := fun a => Realizes b a 1 (o.Group (Price.next o i))
  obtain ⟨l,r,price,_⟩ := cutPrice_spec P ↑g ↑(L+3:Nat)
  have := src.small
  have := src.base
  have := src.floor
  have := src.gap
  have := src.top.low.2
  let fee := Price.fee o L g i
  have eq : (fee:Int)=cutPrice P ↑g ↑(L+3:Nat) :=
    Int.toNat_of_nonneg (Int.le_trans (Int.ofNat_nonneg _) l)
  have band : Wide.Span b fee d := by
    have := src.span
    unfold Wide.Span at *;omega
  obtain ⟨K,peak⟩ := src.peaks (Price.next o i) (Nat.mod_lt _ o.positive)
  apply locate src.base band src.order (by omega) (by omega) (by omega)
    peak _ (src.late i fit pass) pass
  intro c line
  rw [eq]
  exact price c (src.lines _ (Nat.mod_lt _ o.positive) _ line) line

def Timed (o : Orbit b) (C d : Int) (L g h : Nat) :=
  ∀ i<o.groups, Fast b (Price.fee o L g i) (o.Group (Price.next o i)) →
    Located o (Price.next o i) h C d

theorem Bounds.timed (src : Bounds o C d L g) : ∃ H, ∀ h≥H, Timed o C d L g h := by
  apply Timing.synchronize (n:=o.groups)
  intro i small
  by_cases pass : Fast b (Price.fee o L g i) (o.Group (Price.next o i))
  · obtain ⟨H,go⟩ := src.each small pass
    exact ⟨H,fun h big _ => go h big⟩
  exact ⟨0,fun _ _ h => False.elim (pass h)⟩

def Recovery (o : Orbit b) (C d : Int) (B : Nat → Nat) (L g N M h : Nat) :=
  ∀ j, 3≤j → j≤N+2 → ∀ i<o.groups,
    let r := Price.next o i
    let p := Price.next o r
    Fast b (Price.fee o L g i) (o.Group r) →
    ∀ q T w u, Interior b h j T q C d →
      w≤(b-1)*h+(C+j).natAbs → (b-1)*h+h≤u →
      Departure o C h j p T w u →
      (Crossing.layout b d C B).early b h (j-1) p u ∨
      (Crossing.layout b d C B).near b h M (j-1) p u

theorem Recovery.test (recovers : Recovery o C d B L g N M h)
    (time : Timed o C d L g h) (space : N+4≤b) :
    PairTest o (Crossing.layout b d C B) C L g N M h := by
  intro j lo hi i fit r p pass T w u past bound last small large input exit
  obtain ⟨q,whereAt⟩ := time i fit pass j T w lo (by omega) past bound last input
  exact recovers j lo hi i fit pass q T w u whereAt small large exit

def Select (o : Orbit b) (C d : Int) (B : Nat → Nat) (L g N : Nat) :=
  ∀ M₀, ∃ M≥M₀, ∃ K≥PreInner.denominator b,
    ShiftControl b 0 K C (fun h _ => Recovery o C d B L g N M h)

theorem Select.heights (control : Select o C d B L g N)
    (bounds : Bounds o C d L g) (space : N+4≤b) (e : Nat) :
    Heights o (Crossing.layout b d C B) C L g N e := by
  apply Heights.all
  intro M₀
  obtain ⟨M,big,K,cut,w⟩ := control M₀
  obtain ⟨H,go⟩ := bounds.timed
  have := Nat.le_trans (PreInner.denominator_large (by omega : 2≤b)) cut
  exact ⟨M,big,K,cut,w.lift (by omega) (by omega) (fun _ _ =>
    ⟨H,fun h _ hh _ x => Recovery.test x (go h (by omega)) space⟩)⟩
end Observation

end Classification.General.Radix
