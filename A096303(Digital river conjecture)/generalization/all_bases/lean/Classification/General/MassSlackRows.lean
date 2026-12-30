import Classification.General.MassSlackLimit
import Classification.General.RequestsCounts

/-!
The robust comparisons on the actual obstruction rows. The input estimates
and the hypotheses on the sampled records are still required from the
physical argument. The finitely many sites may use different grids and
different rates of convergence.
-/

namespace Classification.General.Requests

open Mass Mass.Slack Obstruction

variable {r : Row} {d : Data} {j i : Nat}

theorem Covered.margin (h : Covered r d) (hr : Required r j i) :
    Certified (normalized r d j i).request :=
  timing_margins (h.timing j i hr).2

theorem Covered.support_margin (h : Covered r d) {top : Int} (ht : d.cap = some top) :
    ∃ z, StrongScalar (guard d).request z := by
  obtain ⟨s, hs, eq⟩ := List.mem_map.mp (h.broad top ht).2.2.2.2.2
  rw [← eq]
  exact ⟨s.z, strong_support hs⟩

theorem row_margins (hr : r ∈ rows) :
    ∃ d ∈ estimates, Covered r d ∧
      (∀ top, d.cap = some top → ∃ z, StrongScalar (guard d).request z) ∧
      (∀ j i, Required r j i → Certified (normalized r d j i).request) := by
  obtain ⟨d, hd, h⟩ := row_covered hr
  exact ⟨d, hd, h, fun _ ht => h.support_margin ht, fun _ _ hs => h.margin hs⟩

theorem Covered.no_hit (h : Covered r d) (hr : Required r j i)
    {a : Nat} {depth : Nat → Nat} {f : Nat → Nat → Nat}
    (approx : Approximation (normalized r d j i).request a depth f) :
    Eventually fun n => ∀ t ≤ deadline (normalized r d j i).request,
      f n t < r.b^(8+depth n) :=
  approx.no_hit (h.margin hr)

theorem eventually_all {α : Type} {P : α → Nat → Prop} (xs : List α)
    (h : ∀ x ∈ xs, Eventually (P x)) :
    Eventually fun n => ∀ x ∈ xs, P x n := by
  induction xs with
  | nil => exact ⟨0, fun _ _ x hx => False.elim (List.not_mem_nil hx)⟩
  | cons x tail ih =>
    have head := h x (.head _)
    have rest := ih (fun y hy => h y (.tail _ hy))
    apply (head.and rest).imp
    intro n hn y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hn.1
    · exact hn.2 y hy

/-- One threshold for all required sites of this row. -/
theorem Covered.simultaneous (h : Covered r d) (hr : r ∈ rows)
    {a : Nat → Nat → Nat} {depth : Nat → Nat → Nat → Nat}
    {f : Nat → Nat → Nat → Nat → Nat}
    (approx : ∀ j i, Required r j i →
      Listed (normalized r d j i).request (a j i) (depth j i) (f j i)) :
    Eventually fun n => ∀ j i, Required r j i →
      ∀ t ≤ deadline (normalized r d j i).request, f j i n t < r.b^(8+depth j i n) := by
  let P (p : Nat × Nat) (n : Nat) := ∀ t ≤ deadline (normalized r d p.1 p.2).request,
    f p.1 p.2 n t < r.b^(8+depth p.1 p.2 n)
  have each : ∀ p ∈ sites r, Eventually (P p) := by
    rintro ⟨j, i⟩ hp
    have req := (sites_iff hr).mp hp
    exact (approx j i req).no_hit (h.timing _ _ req).2
  exact (eventually_all (sites r) each).imp fun _ hn j i req =>
    hn (j, i) ((sites_iff hr).mpr req)

end Classification.General.Requests
