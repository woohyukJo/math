import Classification.General.RadixWideCut
import Classification.General.PreObserve
import Classification.General.RadixDrifts
import Classification.General.PreCuts

/-! The left observation uses the lighter digit weight for a wide gap. The much shorter right interval works at the original weight. -/
namespace Classification.General.Radix
namespace Observation

open Matched PreObserve LinePortion Physical.Pre

variable {b i j k h L U g T N M e m R₀ f q w p : Nat} {C A d : Int} {allow : Int → Prop}
  {o : Orbit b} {B : Nat → Nat}

theorem fixed (hb : 257≤b) (span : Wide.Span b g d) (gcap : g≤b)
    (rot : ∀ k, R₀≤k → Rotates (b^k) allow)
    (peak : LinearPeak b d L allow) (fast : ∀ c, Realizes b c 1 allow → ↑g≤c)
    (low : d≤A) (high : A≤↑g) : ∃ N, ∀ k≥N, PreObserve.Safe b g d A allow k := by
  have wide := span.bound
  have base : 128≤b := by omega
  have fit : PreObserve.width b g A<b := by unfold PreObserve.width;omega
  have len : PreObserve.length d A≤b := by unfold PreObserve.length;omega
  have square : b≤b^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ (by omega)
  have price := PreObserve.line_bound base (by omega : (g:Int)-d≤↑b)
    (by omega : (g:Int)≤↑b) high peak fast
  obtain ⟨I,left⟩ := Wide.initial base span gcap rot peak fast high
    (by unfold PreObserve.length;omega : 0<PreObserve.length d A)
    (by omega) (Nat.le_of_lt fit)
    (by intro;unfold PreObserve.length PreObserve.width;omega)
    (by intro;unfold PreObserve.length PreObserve.width;omega)
  obtain ⟨H,right⟩ := PreObserve.eventual base (by omega : b-1<b) square (Nat.le_of_lt fit)
    (by unfold PreObserve.width;omega) rot price
  refine ⟨I+H,?_⟩
  intro k hk J lo hi x p hj order stop whereAt entry seg ok phase
  have init := height hj entry
  have under : x lo < b^(k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    exact Nat.lt_of_le_of_lt init (Nat.mul_lt_mul_of_pos_right fit (Nat.pow_pos (by omega)))
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨s,l,u,above,below⟩ := WidePrice.crossing order under hit
  have before := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : k+1 ≤ k+2)
  have first : PortionHit b A (b^(k+2)) lo s x (b^(k+2)-s) (x s-b^(k+2)) :=
    ⟨l,seg.restrict (Nat.le_refl _) u,below,by omega,by omega⟩
  have tag := phase.restrict (Nat.le_refl _) u
  rcases whereAt with short|late
  · have pos : 0 < b^k := Nat.pow_pos (by omega)
    have total : s ≤ PreObserve.length d A*b^k := by
      rw [PreObserve.length,Nat.succ_mul ((A-d).toNat+1)]
      omega
    exact left k (by omega) first ok tag (by rw [Nat.zero_mul]; omega) total init
  rw [Nat.pow_succ'] at late stop
  exact right k (by omega) first ok tag (by rw [Nat.sub_mul,Nat.one_mul]; omega) (by omega) init

theorem safe (hb : 257≤b) (span : Wide.Span b g d) (gcap : g≤b)
    (rot : ∀ k, R₀≤k → Rotates (b^k) allow)
    (peak : LinearPeak b d L allow) (fast : ∀ c, Realizes b c 1 allow → ↑g≤c) :
    ∃ N, ∀ k≥N, ∀ A : Int, d≤A → A≤g → PreObserve.Safe b g d A allow k := by
  by_cases small : (g:Int)<d
  · exact ⟨0,by intros;omega⟩
  have each (i : Nat) (hi : i<((g:Int)-d).toNat+1) :=
    fixed hb span gcap rot peak fast (by omega : d≤d+↑i) (by omega)
  obtain ⟨N,all⟩ := Timing.synchronize
    (P:=fun i k => PreObserve.Safe b g d (d+↑i) allow k) each
  refine ⟨N,?_⟩
  intro k hk A lo high
  rw [show A=d+↑(A-d).toNat by omega]
  exact all k hk _ (by omega)
end Observation

end Classification.General.Radix
