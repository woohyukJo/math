import Classification.General.RadixCrossLift

/-! One of two affine inequalities suffices. The number of knot checks is independent of all parameters and of the radix. -/
namespace Classification.General.Radix
namespace Crossing
open Mass

variable {z : Weight} {b d v n k x y s t j i p m W M U q R a h l : Nat}

def Fits (s h t : Nat) :=
  5*t+6≤588*s+4*h ∨ 3*t+2≤348*s+3*h

theorem lifted_break (fit : Fits s h t) (pos : 0<s) :
    Breaks (lifted s h) unitScale 24 1 (t*unitScale) := by
  have tail : tailSum unitScale 1=2677114440 := by decide
  rw [Breaks,tail,show 1+1=2 by decide,lifted_total,firstCap,
    show lifted s h 1=s*54+h by rfl]
  unfold unitScale
  unfold Fits at fit;omega

theorem lifted_certificate (pos : 0<s) (size : 80*s≤k) (large : 12*k≤b)
    (width : m≤80*s) (pay : k*(k-1)^p≤k^p) (cost : Fits s (m/2) (U+W+M+1)) :
    Certificate b W M U m p := by
  have gap := lifted_break cost pos
  unfold Fits at cost
  exact ⟨by omega,s*239+m/2,24,unitScale,1,_,by omega,by omega,by decide,reference_scale,
    lifted_curve pos size large width pay,gap⟩

/-- The speed gap and the width can use different scales in each group. -/
def Allowance (b m W U : Nat) (gap : Int) :=
  ∃ s k t, 0<s ∧ 80*s≤k ∧ 12*k≤b ∧ m≤80*s ∧
    k*60^t≤163^t ∧ k*t≤b ∧ ↑(k*t:Nat)≤gap ∧ Fits s (m/2) (U+W+U+1)

theorem Allowance.test {a : Int} {g : Nat} (aok : Allowance b m W U (↑g-a)) :
    ∃ p, p≤b ∧ a+p≤↑g ∧ Certificate b W U U m p := by
  obtain ⟨s,k,t,pos,size,large,width,cal,cap,pay,fit⟩ := aok
  exact ⟨k*t,cap,by omega,lifted_certificate pos size large width
    (power_gap (by omega) cal (Nat.le_refl _)) fit⟩

theorem schedule {D C : Int} {o : Orbit b} {B : Nat → Nat} {N g : Nat}
    (hb : 257≤b) (order : D≤C) (cap : C≤↑((b+2)/3:Nat))
    (margin : (Reverse.margin b:Int)≤D+↑(b-1:Nat))
    (pos : 1≤N) (room : N+4≤b) (width : ∀ i<o.groups, 1≤B i)
    (peaks : Timing.Peaks o D) (speed : Price.Lines o g)
    (tests : ∀ i<o.groups, Allowance b (Timing.span D (Timing.unit o D C i)) (B i)
      (Timing.size D C N) (↑g-Timing.unit o D C i)) : Schedule o D C N B :=
  harmonic hb order cap margin pos room width peaks speed (fun i fit => (tests i fit).test)
end Crossing

end Classification.General.Radix
