import Classification.General.RadixCrossCertificate

/-! A common block schedule with group-dependent widths. The same schedule admits the scalar and the harmonic estimates. -/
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

def layout (b : Nat) (D C : Int) (B : Nat → Nat) : Plan :=
  ⟨fun _ => D,fun j _ => margins b C j,fun _ i => B i⟩

structure Schedule (o : Orbit b) (D C : Int) (N : Nat) (B : Nat → Nat) : Prop where
  base : 257≤b
  order : D≤C
  cap : C≤↑((b+2)/3:Nat)
  margin : (Reverse.margin b:Int)≤D+↑(b-1:Nat)
  pos : 1≤N
  space : N+4≤b
  width : ∀ i<o.groups, 1≤B i
  toll : ∀ i<o.groups, ∀ A : Int, C≤A → A≤C+↑(N+1:Nat) →
    ∃ H, ∀ h≥H, SiteTiming.Delay b A (o.Group i) (B i) (Timing.size D C N) h (h^3+1)

def Site (o : Orbit b) (D C : Int) (B : Nat → Nat) (j i h : Nat) :=
  SiteTiming.Delay b (C+j) (o.Group i) (B i) (C+j-D).toNat h (h^3+1)

theorem weaken {h : Nat} (test : SiteTiming.Delay b A allow W M h E)
    (l : w≤W) (r : t≤M) : SiteTiming.Delay b A allow w t h E := by
  intro i j x τ gain p hit low ok phase
  have big := Nat.mul_le_mul_right (b^(h-1)) l
  have high := test hit (by omega) ok phase
  have := Nat.mul_le_mul_right (b^(h-1)) r;omega

namespace Schedule
variable (src : Schedule o D C N B)
include src

theorem sites : ∃ H, ∀ h≥H, ∀ j<N+2, ∀ i<o.groups, Site o D C B j i h := by
  apply Timing.synchronize
  intro j le
  apply Timing.synchronize
  intro i small
  obtain ⟨H,use⟩ := src.toll i small (C+j) (by omega) (by omega)
  have := src.order
  exact ⟨H,fun h hi => weaken (use h hi) (Nat.le_refl _) (by unfold Timing.size Timing.span;omega)⟩

theorem lists : ∃ H, ∀ h≥H, ListDelay o (layout b D C B) C h := by
  apply Timing.synchronize (n:=o.groups)
    (P:=fun i h => SiteTiming.Delay b C (o.Group i) 1 (C+2-D).toNat h (h^3+1))
  intro i small
  obtain ⟨H,use⟩ := src.toll i small C (Int.le_refl _) (by omega)
  have := src.pos
  have := src.order
  exact ⟨H,fun h hi => weaken (use h hi) (src.width _ small) (by unfold Timing.size Timing.span;omega)⟩

theorem gate (peak : Timing.Peaks o D)
    (early : Classification.General.Launch.Early b C (Physical.AllPhases o.asRow)) :
    Gate o (layout b D C B) C N := by
  have := src.base
  have := src.margin
  have := src.order
  obtain ⟨H,run⟩ := src.sites
  refine ⟨?_,Widths.of_max (by omega) src.space (by omega) (by intros;rfl),
    fun _ _ => Nat.le_refl _,src.cap,early,⟨H,fun h large => run h large 1 (by omega)⟩,src.lists⟩
  exact fun i hi => ⟨by change D≤↑(b-1:Nat);have := src.cap;omega,peak i hi⟩

theorem delays (L g : Nat) : ∃ H, ∀ h≥H, Delays o (layout b D C B) C L g N h := by
  obtain ⟨H,run⟩ := src.sites
  exact ⟨H,fun h large j _ hi i _ _ => run h large j hi (Price.next o i) (Nat.mod_lt _ o.positive)⟩

theorem floor : (2:Int)-↑(PreInner.slow b)≤D := by
  have := src.margin
  have := src.base
  unfold Reverse.margin at *
  unfold PreInner.slow;omega
end Schedule
end Crossing

end Classification.General.Radix
