import Classification.General.PreTerminalTransfer
import Classification.General.PreDelay
import Classification.General.PreWatch

/-! FastDelay (4) for the small initial heights of the pre-hold
observations. The nontrivial price hypothesis only bounds realized
lines from below. In particular the conclusion applies at a clipped
price without assuming existence of any realized line there. -/
namespace Classification.General.PreTerminal
open Matched LinePortion

variable {b L k U : Nat} {d : Int} {allow : Int → Prop}

theorem Stage.alternative {g : Int} (h : Stage b g d allow L U k)
    (stable : Stable b g allow L U k) : Alternative b g allow k := by
  intro n lo x p firstCut last ord small path ok phase
  have hb := h.base
  have two := Nat.mul_le_mul_right (b^k) (by omega : 2 ≤ n)
  have stop : n*b^k ≤ b^(k+1) := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ last
  by_cases behind : x (max lo (2*b^k)) + gap b U k < 2*b^(k+1)
  · exact Or.inl (h.lowCase path ok phase ord two stop behind)
  have start : lo ≤ 2*b^k := by
    apply Nat.le_of_not_gt
    intro late
    rw [Nat.max_eq_left (Nat.le_of_lt late)] at behind
    have := h.smallGap
    omega
  rw [Nat.max_eq_right start] at behind
  obtain ⟨t,c,miss,a⟩ := first start (Nat.le_of_not_gt behind)
  have time := a.clock
  have limit : t ≤ n*b^k := by omega
  have present := h.project (q:=1) (by decide) (by omega)
    (path.restrict (Nat.le_refl _) limit) ok (phase.restrict (Nat.le_refl _) limit) small
    (c:=c) (Nat.le_trans miss (gap_mono b U (by omega : k ≤ k+1))) a
  have high := h.highCase stable present firstCut last (path.restrict a.ord (Nat.le_refl _))
    ⟨a.clock,a.value⟩
  exact Or.inr (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) high)

/-- Uniform endpoint alternative from the one-scale delay estimate. -/
theorem endpoint {g : Int} (hb : 128 ≤ b) (span : 5*(g-d) ≤ 3*(b:Int)) (low : d ≤ g)
    (cost : 1 ≤ g) (price : g ≤ ↑b)
    (rot : ∀ j, 8 ≤ j → Rotates (b^j) allow)
    (peak : LinearPeak b d L allow) (fast : ∀ c, Realizes b c 1 allow → g ≤ c)
    (delay : Delay b g allow) : ∃ N, ∀ k ≥ N, Alternative b g allow k := by
  obtain ⟨U,N,all⟩ := stages hb (by omega) low cost price rot peak fast delay
  obtain ⟨H,large,stable⟩ := stabilize all
  exact ⟨H,fun k hk => (all k (by omega)).alternative (stable k hk)⟩

/-- Both observation deadlines for every base in [128,256]. -/
theorem ends {g : Nat} (hb : 128 ≤ b) (top : b ≤ 256)
    (span : 5*((g:Int)-d) ≤ 3*(b:Int)) (low : d ≤ ↑g)
    (cost : 1 ≤ g) (price : g ≤ b)
    (rot : ∀ j, 8 ≤ j → Rotates (b^j) allow)
    (peak : LinearPeak b d L allow) (fast : ∀ c, Realizes b c 1 allow → ↑g ≤ c) :
    ∃ N, ∀ k ≥ N, Physical.Pre.Ends b g allow k := by
  have high : (g:Int) ≤ ↑b := by omega
  have delay : Delay b g allow := PreDelay.bound hb top span high rot peak fast
  obtain ⟨N,both⟩ := endpoint hb span low (by omega) high rot peak fast delay
  refine ⟨N,?_⟩
  intro k hk n lo p x cases ord small path ok phase
  exact both k hk (by omega : b-1 ≤ n) (by omega) ord small path ok phase

end Classification.General.PreTerminal
