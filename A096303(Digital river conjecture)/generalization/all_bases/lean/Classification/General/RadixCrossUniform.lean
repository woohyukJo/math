import Classification.General.RadixPowerGap
import Classification.General.RadixCrossTemplate

/-! The same 24 checks give an unbounded family of delays. No new knot calculation is needed when the radix or speed gap grows. -/
namespace Classification.General.Radix
namespace Crossing
open Mass

variable {z : Weight} {b d v n k x y s t j i p m W M U q R : Nat}

theorem scaled_break (size : 5*t+6≤588*s) :
    Breaks (fun i => s*reference i) unitScale 24 1 (t*unitScale) := by
  have tail : tailSum unitScale 1=2677114440 := by decide
  rw [Breaks,tail,show 1+1=2 by decide,total_scale,reference_total,firstCap]
  unfold unitScale
  omega

theorem uniform_certificate (pos : 0<s) (size : 80*s≤k) (large : 12*k≤b)
    (width : m≤k) (pay : k*(k-1)^p≤k^p) (cost : 5*(U+W+M+1)+6≤588*s) :
    Certificate b W M U m p :=
  ⟨by omega,s*239,24,unitScale,1,_,by omega,by omega,by decide,reference_scale,
    reference_curve pos size large width pay,scaled_break cost⟩

theorem uniform_delay {D a A : Int} {allow : Int → Prop} {N : Nat}
    (pos : 0<s) (size : 80*s≤k) (large : 12*k≤b) (width : m≤k)
    (cal : k*60^t≤163^t) (enough : k*t≤p) (price : p≤b)
    (cost : 5*(U+W+M+1)+6≤588*s)
    (top : a≤↑b) (offset : a-D=↑m)
    (rotate : ∀ k, N≤k → Matched.Rotates (b^k) allow)
    (data : Timing.Floors b D a p allow) (low : D≤A) (high : A-D≤↑U) :
    ∃ H, ∀ h≥H, SiteTiming.Delay b A allow W M h (h^3+1) :=
  (uniform_certificate pos size large width (power_gap (by omega) cal enough) cost).delay
    (by omega) price top offset rotate data low high
end Crossing

end Classification.General.Radix
