import Classification.General.RadixTimingWindow

/-! The same weight test covers the terminal list, the first block and every surviving group. The common height is chosen after taking all finitely many local thresholds. -/
namespace Classification.General.Radix
namespace Timing

open Mass Mass.Slack DigitBand LinePrice LinePortion Matched

variable {b k j d t w u v N T W G X E P Q M : Nat}
  {A a c slope : Int} {z : Weight} {rate : Rate} {allow : Int → Prop}

open OrderedCharge (Compare)
variable {p s R L K : Nat} {D C : Int}

variable {e g h i : Nat} {o : Orbit b}

theorem synchronize {P : Nat → Nat → Prop} {n : Nat}
    (each : ∀ i<n, ∃ H, ∀ h≥H, P i h) : ∃ H, ∀ h≥H, ∀ i<n, P i h := by
  let fit := fun i : Fin n => Classical.choose (each i i.isLt)
  obtain ⟨N,all⟩ := fin_bound fit
  exact ⟨N,fun h hh i hi => Classical.choose_spec (each i hi) h
    (Nat.le_trans (all ⟨i,hi⟩) hh)⟩

def DelayAt (o : Orbit b) (D C : Int) (j i h : Nat) :=
  SiteTiming.Delay b (C+j) (o.Group i)
    ((plan o D C).right j i) ((plan o D C).deadline o C j i) h (h^3+1)

namespace Window
variable (src : Window b D C g N)
include src

theorem lists (peak : Peaks o D) (speed : Price.Lines o g) :
    ∃ H, ∀ h≥H, ListDelay o (plan o D C) C h := by
  apply synchronize (n:=o.groups)
    (P:=fun i h => SiteTiming.Delay b C (o.Group i) 1 (C+2-D).toNat h (h^3+1))
  intro i hi
  have := src.order
  have := src.pos
  exact (src.priced peak speed hi (by omega : C≤C+↑(N+1:Nat))
    (by unfold size span;omega : (C+2-D).toNat≤size D C N)
    (by omega : 1≤span D (unit o D C i)+2)).delay

theorem sites (peak : Peaks o D) (speed : Price.Lines o g) :
    ∃ H, ∀ h≥H, ∀ j<N+2, ∀ i<o.groups, DelayAt o D C j i h := by
  apply synchronize (n:=N+2)
  intro j lt
  apply synchronize (n:=o.groups)
  intro i hi
  have := src.order
  have width : (plan o D C).deadline o C j i≤size D C N := by
    change (C+↑j-D).toNat≤span D C+N+1
    unfold span;omega
  exact (src.priced peak speed hi (by omega : C+↑j≤C+↑(N+1:Nat))
    width (Nat.le_refl _)).delay

theorem delays (peak : Peaks o D) (speed : Price.Lines o g) (L : Nat) :
    ∃ H, ∀ h≥H, Delays o (plan o D C) C L g N h := by
  obtain ⟨H,run⟩ := src.sites peak speed
  exact ⟨H,fun h large j _ hi i _ _ =>
    run h large j hi (Price.next o i) (Nat.mod_lt _ o.positive)⟩

theorem gate (peak : Peaks o D) (speed : Price.Lines o g)
    (early : Classification.General.Launch.Early b C (Physical.AllPhases o.asRow)) :
    Gate o (plan o D C) C N := by
  have := src.base
  have := src.margin
  have := src.order
  obtain ⟨H,run⟩ := src.sites peak speed
  refine ⟨?_,Widths.of_max (by omega) src.space (by omega) (by intros;rfl),
    fun _ _ => Nat.le_refl _,src.cap,early,⟨H,fun h large => run h large 1 (by omega)⟩,
    src.lists peak speed⟩
  exact fun i hi => ⟨by change D≤↑(b-1:Nat);have := src.cap;omega,peak i hi⟩

theorem floor : (2:Int)-↑(PreInner.slow b)≤D := by
  have := src.base
  have := src.margin
  unfold Reverse.margin at this
  unfold PreInner.slow;omega
end Window
end Timing

end Classification.General.Radix
