import Classification.General.MassSlackEntry

/-!
Conditional asymptotic comparison on b-adic grids. Neither exact budgets
nor a common rate of convergence for the finitely many cuts is required.
The hypotheses below concern only the record values sampled at these cuts.
-/

namespace Classification.General.Mass.Slack

/-- Excess in the scalar comparison, divided by the position mass
    denominator and by the multiplier used to clear z^(j−u). -/
def SingleVanish (r : Request) (z : Weight) (j : Nat)
    (depth : Nat → Nat) (f : Nat → Nat → Nat) :=
  Vanishing (fun n => z.n^(r.u-j) * mass r z (depth n) (f n (deadline r)))
    (fun n => z.n^(r.u-j) * mass r z (depth n) (f n 0) +
      z.q^(r.u-j) * mass r z (depth n) (lift r (depth n) (deadline r)))
    (fun n => z.n^(r.u-j) * total r z (depth n))

/-- At an interval ending at c, the excess is relative to the common
    denominator for that particular choice of weight. -/
def IncrementVanish (r : Request) (depth : Nat → Nat) (f : Nat → Nat → Nat)
    (s : Nat) (c : Cut) :=
  Vanishing
    (fun n => balance r c.z (8+depth n) (lift r (depth n) s) (f n c.time))
    (fun n => balance r c.z (8+depth n) (lift r (depth n) c.time) (f n s))
    (fun n => factorD r c.z * total r c.z (depth n))

def StepsVanish (r : Request) (depth : Nat → Nat) (f : Nat → Nat → Nat) :
    Nat → List Cut → Prop
  | _, [] => True
  | s, c :: tail =>
    IncrementVanish r depth f s c ∧ StepsVanish r depth f c.time tail

variable {r : Request} {z : Weight} {cs : List Cut} {depth : Nat → Nat}
  {f : Nat → Nat → Nat} {j s : Nat}

theorem StepsVanish.within (h : StepsVanish r depth f s cs) :
    Eventually fun n => Steps r (depth n) (f n) s cs := by
  induction cs generalizing s with
  | nil => exact ⟨0, fun _ _ => trivial⟩
  | cons c tail ih =>
    rw [StepsVanish] at h
    exact (Vanishing.within h.1).and (ih h.2)

theorem StrongScalar.eventual (h : StrongScalar r z) (hj : j ≤ r.h)
    (near : Near r ((j+r.w)*r.b^7) depth (fun n => f n 0))
    (inc : SingleVanish r z j depth f)
    (bound : Eventually fun n => f n (deadline r) ≤ r.b^(8+depth n)) :
    Eventually fun n => f n (deadline r) < r.b^(8+depth n) := by
  have hr := h.valid.shape
  have hw := hr.2.2.2.2.2.2.1
  have lt : (j+r.w)*r.b^7 < r.b^8 := by
    rw [Nat.pow_succ' (n := 7)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hr.base)
  have entry := (near.entry hr h.valid.weight lt).within
  exact (entry.and ((Vanishing.within inc).and bound)).imp fun n hn =>
    h.no_hit (k := depth n) (f := f n) hj hn.1 hn.2.1 hn.2.2

theorem StrongSubdivision.first (h : StrongSubdivision r cs)
    (near : Near r (initial r) depth (fun n => f n 0)) :
    Eventually fun n => First r (depth n) (f n) 0 (initial r) cs := by
  have hr := h.valid.shape
  have hw := hr.2.2.2.2.2.2.1
  have lt : initial r < r.b^8 := by
    rw [initial, Nat.pow_succ' (n := 7)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hr.base)
  cases h.valid.path with
  | done eq _ =>
    have hp : 0 < deadline r := Nat.mul_pos hr.2.2.2.2.1 (Nat.pow_pos hr.base)
    exact False.elim (Nat.ne_of_gt hp eq.symm)
  | more step _ => exact (near.entry hr step.weight lt).within

theorem StrongSubdivision.eventual (h : StrongSubdivision r cs)
    (near : Near r (initial r) depth (fun n => f n 0))
    (inc : StepsVanish r depth f 0 cs)
    (bound : Eventually fun n => ∀ t ≤ deadline r, f n t ≤ r.b^(8+depth n)) :
    Eventually fun n => f n (deadline r) < r.b^(8+depth n) := by
  exact ((h.first near).and (inc.within.and bound)).imp fun n hn =>
    h.no_hit hn.1 hn.2.1 hn.2.2

/-- An eventual result for a sequence of truncated running maxima. The
    original motion must still supply the normalized increment estimates.
    A fixed positive excess at a cut is not among the assumptions. -/
theorem eventual_no_hit (cert : Certified r) (hj : j ≤ r.h)
    (near : Near r ((j+r.w)*r.b^7) depth (fun n => f n 0))
    (single : ∀ z, StrongScalar r z → SingleVanish r z j depth f)
    (many : ∀ cs, StrongSubdivision r cs → StepsVanish r depth f 0 cs)
    (record : Eventually fun n => ∀ t ≤ deadline r, f n t ≤ f n (deadline r))
    (bound : Eventually fun n => f n (deadline r) ≤ r.b^(8+depth n)) :
    Eventually fun n => ∀ t ≤ deadline r, f n t < r.b^(8+depth n) := by
  have last : Eventually fun n => f n (deadline r) < r.b^(8+depth n) := by
    rcases cert with ⟨z, h⟩ | ⟨cuts, h⟩
    · exact h.eventual hj near (single z h) bound
    · have hz := h.valid.zero
      rw [show j = 0 by omega, Nat.zero_add] at near
      exact h.eventual near (many cuts h) ((record.and bound).imp fun _ hs t ht =>
        Nat.le_trans (hs.1 t ht) hs.2)
  exact (record.and last).imp fun _ hn t ht => Nat.lt_of_le_of_lt (hn.1 t ht) hn.2

/-- An o(1) positive excess in the position coordinate suffices at entry.
    When the grid is too coarse for a requested precision, the excess
    must already be zero. -/
theorem Vanishing.near {x : Nat} {y : Nat → Nat} (hr : r.Valid)
    (h : Vanishing y (fun n => lift r (depth n) x) (fun n => r.b^(8+depth n))) :
    Near r x depth y := by
  intro m
  apply (h (r.b^(8+m))).imp
  intro n hn
  let excess := y n - lift r (depth n) x
  have le : r.b^m * excess ≤ r.b^(depth n) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hr.base (n := 8))
    rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    exact hn
  by_cases small : y n ≤ lift r (depth n) x
  · exact Or.inl small
  · have pos : 1 ≤ excess := Nat.sub_pos_of_lt (Nat.lt_of_not_le small)
    have hp := hr.1
    have hd : m ≤ depth n := by
      apply Nat.le_of_not_gt
      intro bad
      have upper := Nat.le_trans (Nat.mul_le_mul_left _ pos) le
      rw [Nat.mul_one] at upper
      exact Nat.not_le_of_gt (Nat.pow_lt_pow_of_lt (by omega : 1 < r.b) bad) upper
    have bound : excess ≤ r.b^(depth n-m) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hr.base (n := m))
      rw [Nat.mul_comm _ (r.b^(depth n-m)), Nat.pow_sub_mul_pow _ hd]
      exact le
    exact Or.inr ⟨hd, by unfold excess at bound; omega⟩

theorem Certified.shape (cert : Certified r) : r.Valid := by
  rcases cert with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h.valid.shape

/-- A family of finite record samples. Depth may depend on the sample
    number. All excesses are measured relative to their own denominators. -/
structure Approximation (r : Request) (j : Nat) (depth : Nat → Nat)
    (f : Nat → Nat → Nat) : Prop where
  coeff : j ≤ r.h
  position : Vanishing (fun n => f n 0) (fun n => start r j (depth n))
    (fun n => r.b^(8+depth n))
  single : ∀ z, StrongScalar r z → SingleVanish r z j depth f
  many : ∀ cs, StrongSubdivision r cs → StepsVanish r depth f 0 cs
  record : Eventually fun n => ∀ t ≤ deadline r, f n t ≤ f n (deadline r)
  bound : Eventually fun n => f n (deadline r) ≤ r.b^(8+depth n)

theorem Approximation.no_hit (a : Approximation r j depth f) (cert : Certified r) :
    Eventually fun n => ∀ t ≤ deadline r, f n t < r.b^(8+depth n) :=
  eventual_no_hit cert a.coeff (Vanishing.near cert.shape a.position)
    a.single a.many a.record a.bound

theorem timing_no_hit (hr : r ∈ timingRequests) (a : Approximation r j depth f) :
    Eventually fun n => ∀ t ≤ deadline r, f n t < r.b^(8+depth n) :=
  a.no_hit (timing_margins hr)

/-- Only budgets for the actual finite witness are needed. A scalar request
    has no subdivision obligations, and conversely. -/
structure Listed (r : Request) (j : Nat) (depth : Nat → Nat)
    (f : Nat → Nat → Nat) : Prop where
  coeff : j ≤ r.h
  position : Vanishing (fun n => f n 0) (fun n => start r j (depth n))
    (fun n => r.b^(8+depth n))
  single : ∀ s ∈ scalarCases, s.req = r → SingleVanish r s.z j depth f
  many : ∀ c ∈ intervalCases, c.req = r → StepsVanish r depth f 0 c.cuts
  record : Eventually fun n => ∀ t ≤ deadline r, f n t ≤ f n (deadline r)
  bound : Eventually fun n => f n (deadline r) ≤ r.b^(8+depth n)

theorem Listed.no_hit (a : Listed r j depth f) (hr : r ∈ timingRequests) :
    Eventually fun n => ∀ t ≤ deadline r, f n t < r.b^(8+depth n) := by
  have near := Vanishing.near (timing_margins hr).shape a.position
  have last : Eventually fun n => f n (deadline r) < r.b^(8+depth n) := by
    rcases List.mem_append.mp hr with one | many
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp one
      exact (strong_scalar hs).eventual a.coeff near (a.single s hs rfl) a.bound
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp many
      have sub := strong_subdivision hc
      have hz := sub.valid.zero
      have hj := a.coeff
      rw [show j = 0 by omega, Nat.zero_add] at near
      exact sub.eventual near (a.many c hc rfl) ((a.record.and a.bound).imp fun _ hs t ht =>
        Nat.le_trans (hs.1 t ht) hs.2)
  exact (a.record.and last).imp fun _ hn t ht => Nat.lt_of_le_of_lt (hn.1 t ht) hn.2

end Classification.General.Mass.Slack
