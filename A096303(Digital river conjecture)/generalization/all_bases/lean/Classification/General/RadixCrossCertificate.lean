import Classification.General.RadixCrossPrice

/-! An integer harmonic certificate for a whole range of coefficients. It permits a different rational weight at each knot and keeps the stronger first-knot bound. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u w y F K H E L M R Q U W V N d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

variable {τ : Nat → Nat}

variable {σ : Nat → Nat}

open Mass LinePrice DigitBand
variable {T : Nat} {z : Weight} {rate : Rate} {a : Int}

def TestKnot (b m p x y : Nat) :=
  y=0 ∨ ∃ z, Timing.WeightBounds b z m p ∧
    Timing.Strict b z (signedRate z (y-1) m) (y-x+1) 0

structure Curve (b m p L q : Nat) (σ : Nat → Nat) : Prop where
  start : σ 0=0
  mono : ∀ i, σ i≤σ (i+1)
  cap : ∀ i≤q, σ i≤L
  test : ∀ i<q, TestKnot b m p (σ i) (σ (i+1))

theorem Curve.lower (src : Curve b m p L q σ)
    (hb : 128≤b) (cap : L+2≤b) (small : p≤b) (top : a≤↑b) (offset : a-D=↑m)
    (rotate : ∀ k, N≤k → Rotates (b^k) allow)
    (data : Timing.Floors b D a p allow) : Lower b D allow L q σ := by
  refine ⟨src.start,src.mono,src.cap,?_⟩
  intro i fit d first v last
  have bound := src.cap (i+1) fit
  rcases src.test i fit with zero|⟨z,weight,gap⟩
  · omega
  have price := adjust (A:=D+↑d) (m:=m) (d:=σ (i+1)-1)
    hb weight small top (by omega) data (by omega)
  exact exclude_child (by omega) weight.valid (by omega) (by omega) rotate price gap

def Certificate (b W M U m p : Nat) :=
  W<b ∧ ∃ L q R j σ, L+2≤b ∧ L+M+1≤b ∧ j+1≤q ∧ Scale q R ∧
    Curve b m p L q σ ∧ Breaks σ R q j ((U+W+M+1)*R)

theorem Certificate.delay (src : Certificate b W M U m p)
    (hb : 128≤b) (small : p≤b) (top : a≤↑b) (offset : a-D=↑m)
    (rotate : ∀ k, N≤k → Rotates (b^k) allow)
    (data : Timing.Floors b D a p allow) (low : D≤A) (high : A-D≤↑U) :
    ∃ H, ∀ h≥H, SiteTiming.Delay b A allow W M h (h^3+1) := by
  obtain ⟨width,L,q,R,j,σ,cap,outer,fit,scale,curve,gap⟩ := src
  have bound := curve.lower hb cap small top offset rotate data
  obtain ⟨K,peak⟩ := data.peak
  exact bound.delay scale fit (by omega) rotate peak low width cap (by omega)
    (Nat.mul_le_mul_right _ (by omega)) gap
end Crossing

end Classification.General.Radix
