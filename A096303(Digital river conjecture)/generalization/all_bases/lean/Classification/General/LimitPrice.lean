import Classification.General.MassSlackRows
import Classification.General.LinePrice

/-!
Transport a line estimate with arbitrarily small normalized error to
the exact finite entrance tests. A line is chosen separately at each
cut and each order. Only the tested weights occur in the hypotheses.
-/

namespace Classification.General.LinePrice

open Mass Mass.Slack

/-- The error is at most 1/E of the total mass for positive E. -/
def Rate.Allows (x : Rate) (E total a₀ a₁ s₀ s₁ : Nat) : Prop :=
  E * (x.den * (a₁-a₀) - x.num * (s₁-s₀)) ≤ x.den*total

theorem Rate.Allows.transfer {x : Rate} {E total a₀ a₁ s₀ s₁ D N : Nat}
    (gap : x.Allows E total a₀ a₁ s₀ s₁)
    (pos : x.Positive) (le : x.num*D ≤ N*x.den) (ht : s₀ ≤ s₁) :
    E*((D*a₁+N*s₀)-(D*a₀+N*s₁)) ≤ D*total := by
  have he : D*a₁+N*s₀-(D*a₀+N*s₁) = D*(a₁-a₀)-N*(s₁-s₀) := by
    have := Nat.mul_le_mul_left N ht
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    omega
  rw [he]
  apply Nat.le_of_mul_le_mul_left _ pos.2
  have h := Nat.mul_le_mul_left D gap
  rw [Nat.mul_left_comm D E, Nat.mul_sub_left_distrib,
    Nat.mul_left_comm D x.den, ← Nat.mul_assoc D x.num, Nat.mul_comm D x.num,
    Nat.mul_left_comm D x.den] at h
  have lift := Nat.mul_le_mul_right (s₁-s₀) le
  rw [Nat.mul_comm N x.den, Nat.mul_assoc x.den] at lift
  rw [Nat.mul_left_comm x.den E, Nat.mul_sub_left_distrib]
  exact Nat.le_trans (Nat.mul_le_mul_left E (Nat.sub_le_sub_left lift _)) h

/-- An upper bound by some permitted line on the sampled interval [s,t],
up to any fixed positive normalized error at all sufficiently late stages. -/
def Approximable (r : Request) (z : Weight) (d a A : Int)
    (depth : Nat → Nat) (f : Nat → Nat → Nat) (s t : Nat) : Prop :=
  ∀ E : Nat, Eventually fun n =>
    ∃ c v, Permitted r d a c v ∧ (line r z A c v).Allows E (total r z (depth n))
      (mass r z (depth n) (f n s)) (mass r z (depth n) (f n t))
      (mass r z (depth n) (lift r (depth n) s)) (mass r z (depth n) (lift r (depth n) t))

variable {r : Request} {z : Weight} {d a t A : Int} {depth : Nat → Nat}
  {f : Nat → Nat → Nat} {s x : Nat} {cut : Cut} {cuts : List Cut}

theorem Approximable.single (src : Approximable r z d a A depth f 0 (deadline r))
    (h : Scalar r z) (p : Parameters r d a t A) :
    SingleVanish r z (a-d).toNat depth f := by
  intro E
  refine (src E).imp ?_
  rintro n ⟨c,v,ok,gap⟩
  have lo : mass r z (depth n) (lift r (depth n) 0) = 0 := by
    simp [mass,lift,cumulative_zero]
  rw [lo] at gap
  have eq := gap.transfer (line_pos h.toAdmissible A c v) (scalar_bound h p ok) (Nat.zero_le _)
  rw [Nat.mul_zero, Nat.add_zero] at eq
  exact eq

theorem Approximable.increment (src : Approximable r cut.z d a A depth f s cut.time)
    (h : Step r s x cut) (zero : r.h = 0) (p : Parameters r d a t A) :
    IncrementVanish r depth f s cut := by
  intro E
  refine (src E).imp ?_
  rintro n ⟨c,v,ok,gap⟩
  have top : cut.time*r.b^(depth n) ≤ r.b^(8+depth n) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_trans h.time_le (Nat.le_of_lt h.shape.short))
  have ht := cumulative_mono h.weight h.shape.base
    (Nat.mul_le_mul_right (r.b^(depth n)) (Nat.le_of_lt h.later)) top
  exact gap.transfer (line_pos h.toAdmissible A c v) (interval_bound h.toAdmissible zero p ok) ht

def ApproxCuts (r : Request) (d a A : Int) (depth : Nat → Nat) (f : Nat → Nat → Nat) :
    Nat → List Cut → Prop
  | _, [] => True
  | s, cut :: rest =>
    Approximable r cut.z d a A depth f s cut.time ∧ ApproxCuts r d a A depth f cut.time rest

theorem ApproxCuts.increments (trace : Trace r s x cuts) (zero : r.h = 0)
    (p : Parameters r d a t A) (src : ApproxCuts r d a A depth f s cuts) :
    StepsVanish r depth f s cuts := by
  induction trace with
  | done => exact trivial
  | more step _ ih =>
    rw [ApproxCuts] at src
    rw [StepsVanish]
    exact ⟨src.1.increment step zero p, ih src.2⟩

/-- Only the listed weights and intervals are needed. The comparison law
can be different on different cuts, with no uniform rate of convergence. -/
structure Sampled (r : Request) (d a t A : Int)
    (depth : Nat → Nat) (f : Nat → Nat → Nat) : Prop where
  param : Parameters r d a t A
  position : Vanishing (fun n => f n 0) (fun n => start r (a-d).toNat (depth n))
    (fun n => r.b^(8+depth n))
  record : Eventually fun n => ∀ u ≤ deadline r, f n u ≤ f n (deadline r)
  bound : Eventually fun n => f n (deadline r) ≤ r.b^(8+depth n)
  single : ∀ s ∈ scalarCases, s.req = r → Approximable r s.z d a A depth f 0 (deadline r)
  many : ∀ c ∈ intervalCases, c.req = r → ApproxCuts r d a A depth f 0 c.cuts

theorem Sampled.listed (g : Sampled r d a t A depth f) :
    Listed r (a-d).toNat depth f := by
  refine ⟨g.param.index,g.position,?_,?_,g.record,g.bound⟩
  · rintro s hs rfl
    exact (g.single s hs rfl).single (scalarCases_sound hs) g.param
  · rintro c hc rfl
    have good := intervalCases_sound hc
    exact ApproxCuts.increments good.path good.zero g.param (g.many c hc rfl)

theorem Sampled.no_hit (g : Sampled r d a t A depth f) (hr : r ∈ timingRequests) :
    Eventually fun n => ∀ u ≤ deadline r, f n u < r.b^(8+depth n) := g.listed.no_hit hr

/-- One eventual conclusion for all required tests on an obstruction row.
No input for a discarded group or an unchecked weight is demanded. -/
theorem sampled_row {R : Obstruction.Row} {D : Requests.Data}
    (hr : R ∈ Obstruction.rows) (covered : Requests.Covered R D)
    {k : Nat → Nat → Nat → Nat} {g : Nat → Nat → Nat → Nat → Nat}
    (src : ∀ j i, Requests.Required R j i → ∃ d a t A : Int,
      Sampled (Requests.normalized R D j i).request d a t A (k j i) (g j i)) :
    Eventually fun n => ∀ j i, Requests.Required R j i →
      ∀ u ≤ deadline (Requests.normalized R D j i).request,
        g j i n u < R.b^(8+k j i n) := by
  let P (p : Nat × Nat) (n : Nat) := ∀ u ≤ deadline (Requests.normalized R D p.1 p.2).request,
    g p.1 p.2 n u < R.b^(8+k p.1 p.2 n)
  have each : ∀ p ∈ Requests.sites R, Eventually (P p) := by
    rintro ⟨j,i⟩ hp
    have hs := (Requests.sites_iff hr).mp hp
    obtain ⟨_,_,_,_,h⟩ := src j i hs
    exact h.no_hit (covered.timing j i hs).2
  exact (Requests.eventually_all (Requests.sites R) each).imp fun _ hn j i hs =>
    hn (j,i) ((Requests.sites_iff hr).mpr hs)

end Classification.General.LinePrice
