import Classification.General.LimitPrice
import Classification.General.GridContinuity

/-! A sampled record satisfying the listed line comparisons cannot be
arbitrarily close to the top at the deadline. Raising that one point to
the target would preserve the comparisons by uniform continuity and
contradict the existing strict finite-grid certificates. -/
namespace Classification.General

theorem LinePrice.Rate.Allows.raise {rate : LinePrice.Rate}
    {E total a₀ a₁ b₀ b₁ s₀ s₁ : Nat}
    (gap : rate.Allows (2*E) total a₀ a₁ s₀ s₁)
    (left : a₀ ≤ b₀) (right : 2*E*(b₁-a₁) ≤ total) :
    rate.Allows E total b₀ b₁ s₀ s₁ := by
  have raw := Nat.mul_le_mul_left rate.den
    (by omega : b₁-b₀ ≤ (a₁-a₀)+(b₁-a₁))
  rw [Nat.mul_add] at raw
  have split : rate.den*(b₁-b₀)-rate.num*(s₁-s₀) ≤
      (rate.den*(a₁-a₀)-rate.num*(s₁-s₀)) + rate.den*(b₁-a₁) := by omega
  have charge := Nat.mul_le_mul_left E split
  rw [Nat.mul_add] at charge
  have added := Nat.mul_le_mul_left rate.den right
  rw [Nat.mul_left_comm rate.den (2*E), Nat.mul_assoc 2 E] at added
  unfold LinePrice.Rate.Allows at gap ⊢
  rw [Nat.mul_assoc 2 E] at gap
  omega

namespace SiteTiming

open Mass Mass.Slack

def clamp (q : Request) (depth : Nat → Nat) (f : Nat → Nat → Nat) (n s : Nat) : Nat :=
  if s = deadline q then q.b^(8+depth n) else f n s

/-- Closeness at every fixed resolution of the position grid. -/
def AtTop (q : Request) (depth : Nat → Nat) (f : Nat → Nat → Nat) : Prop :=
  ∀ p : Nat, Eventually fun n =>
    q.b^(8+depth n)-f n (deadline q) ≤ q.b^(8+depth n-p)

variable {q : Request} {z : Weight} {depth : Nat → Nat} {f : Nat → Nat → Nat}
    {d a t A : Int} {s u : Nat}

private theorem at_end (q : Request) (depth : Nat → Nat) (f : Nat → Nat → Nat) (n : Nat) :
    clamp q depth f n (deadline q) = q.b^(8+depth n) := if_pos rfl

private theorem clamp_le (bounded : ∀ n s, f n s ≤ q.b^(8+depth n)) (n s : Nat) :
    clamp q depth f n s ≤ q.b^(8+depth n) := by
  unfold clamp
  split
  · exact Nat.le_refl _
  exact bounded n s

private theorem le_clamp (bounded : ∀ n s, f n s ≤ q.b^(8+depth n)) (n s : Nat) :
    f n s ≤ clamp q depth f n s := by
  unfold clamp
  split
  · exact bounded n s
  exact Nat.le_refl _

variable (near : AtTop q depth f) (hb : 2 ≤ q.b) (deep : ∀ n, n ≤ depth n)
    (bounded : ∀ n s, f n s ≤ q.b^(8+depth n))
include near hb deep bounded

private theorem clamp_mass (hz : z.Valid) (s E : Nat) :
    Eventually fun n => E*(mass q z (depth n) (clamp q depth f n s) -
      mass q z (depth n) (f n s)) ≤ total q z (depth n) := by
  obtain ⟨p, modulus⟩ := GridContinuity.forward hb hz E
  obtain ⟨N, close⟩ := near p
  refine ⟨N+p, ?_⟩
  intro n hn
  have := deep n
  apply modulus _ (by omega : p ≤ 8+depth n) _ _ (le_clamp bounded n s)
    (clamp_le bounded n s)
  by_cases eq : s = deadline q
  · rw [eq, at_end]
    exact close n (by omega)
  rw [clamp, if_neg eq, Nat.sub_self]
  exact Nat.zero_le _

theorem clamp_line (hz : z.Valid)
    (line : LinePrice.Approximable q z d a A depth f s u) :
    LinePrice.Approximable q z d a A depth (clamp q depth f) s u := by
  intro E
  refine ((line (2*E)).and (clamp_mass near hb deep bounded hz u (2*E))).imp ?_
  rintro n ⟨⟨c, v, allowed, gap⟩, extra⟩
  have mono := cumulative_mono hz (by omega : 0 < q.b) (le_clamp bounded n s) (clamp_le bounded n s)
  exact ⟨c, v, allowed, gap.raise mono extra⟩

theorem clamp_cuts {x : Nat} {cuts : List Cut} (trace : Trace q s x cuts)
    (lines : LinePrice.ApproxCuts q d a A depth f s cuts) :
    LinePrice.ApproxCuts q d a A depth (clamp q depth f) s cuts := by
  induction trace with
  | done => exact trivial
  | more step _ ih =>
    rw [LinePrice.ApproxCuts] at lines ⊢
    exact ⟨clamp_line near hb deep bounded step.weight lines.1, ih lines.2⟩

theorem no_approach (listed : q ∈ timingRequests)
    (g : LinePrice.Sampled q d a t A depth f) : False := by
  have valid := (timing_margins listed).shape
  have positive : 0 < deadline q := Nat.mul_pos valid.2.2.2.2.1 (Nat.pow_pos valid.base)
  have startEq : (fun n => clamp q depth f n 0) = (fun n => f n 0) := by
    funext n
    exact if_neg (Nat.ne_of_lt positive)
  have raised : LinePrice.Sampled q d a t A depth (clamp q depth f) := by
    refine ⟨g.param, ?_, ⟨0, ?_⟩, ⟨0, fun n _ => clamp_le bounded n _⟩, ?_, ?_⟩
    · rw [startEq]
      exact g.position
    · intro n _ s _
      rw [at_end]
      exact clamp_le bounded n s
    · rintro c hc rfl
      exact clamp_line near hb deep bounded (scalarCases_sound hc).weight (g.single c hc rfl)
    · rintro c hc rfl
      exact clamp_cuts near hb deep bounded (intervalCases_sound hc).path (g.many c hc rfl)
  obtain ⟨N, noHit⟩ := raised.no_hit listed
  have impossible := noHit N (Nat.le_refl _) _ (Nat.le_refl _)
  rw [at_end] at impossible
  exact Nat.lt_irrefl _ impossible

end SiteTiming
end Classification.General
