import Classification.General.TimingDelay
import Classification.General.MatchedCells

/-! The nonterminal timing requests in FiniteEntrance. Coefficients
and widths are kept in physical units through the final conversion.
Only required groups receive a comparison hypothesis. -/
namespace Classification.General.SiteTiming

open Mass Mass.Slack

abbrev request (r : Obstruction.Row) (D : Requests.Data) (j i : Nat) :=
  (Requests.normalized r D j i).request

def common (D : Requests.Data) (j : Nat) := D.cap.isSome && decide (j ≤ 2)

def later (D : Requests.Data) (j : Nat) := D.cap.isSome && decide (3 ≤ j)

/-- The group before the hold determines the lower coefficient. -/
def floor (D : Requests.Data) (j i : Nat) : Int :=
  if common D j then D.floorMin else D.floor[i]?.getD 0

/-- The following group determines the deadline for nonterminal blocks. -/
def post (r : Obstruction.Row) (D : Requests.Data) (j i : Nat) : Int :=
  if common D j then D.floorMin else D.floor[Obstruction.nextGroup r.table i]?.getD 0

def cap (D : Requests.Data) (i : Nat) := D.cap.getD (D.floor[i]?.getD 0)

def speed (r : Obstruction.Row) (D : Requests.Data) (j i : Nat) : Int :=
  let raw := D.speed[i]?.getD 0
  if later D j then max raw (Requests.labelMin r j i) else raw

def width (r : Obstruction.Row) (D : Requests.Data) (j i : Nat) :=
  if later D j && j == r.J-1 then 0 else D.width[i]?.getD 0

def launch (r : Obstruction.Row) (D : Requests.Data) (j i : Nat) (a : Int) :=
  (a-floor D j i).toNat + width r D j i

def time (r : Obstruction.Row) (D : Requests.Data) (j i : Nat) :=
  (D.C+j-post r D j i).toNat

structure Inputs (r : Obstruction.Row) (D : Requests.Data) (j i : Nat) (a : Int) : Prop where
  lower : floor D j i ≤ a
  upper : a ≤ cap D i
  lines : Comparison (request r D j i) (floor D j i) a (D.C+j) (Matched.Group r i)

variable {r : Obstruction.Row} {D : Requests.Data} {j i : Nat} {a : Int}

theorem cap_le (covered : Requests.Covered r D) (hi : i < r.table.second.length) :
    cap D i ≤ D.C := by
  unfold cap
  cases eq : D.cap with
  | none =>
    have inside : i < D.floor.length := by rwa [covered.shape.2.2.1]
    rw [List.getElem?_eq_getElem inside]
    exact covered.floors _ (List.getElem_mem inside)
  | some top =>
    have limits := (covered.broad top eq).1
    exact limits.2.2.2.2.1

/-- The request's height, offset, speed price, width and deadline
are the actual signed data. None of the subtractions are truncated. -/
theorem coordinates (covered : Requests.Covered r D) (req : Requests.Required r j i) (hj : 1 ≤ j) :
    let q := request r D j i
    q.b = r.b ∧ (q.h : Int) = cap D i-floor D j i ∧ (q.u : Int) = D.C+j-floor D j i ∧
    (q.p : Int) = speed r D j i-cap D i ∧ q.w = width r D j i ∧
    (q.v : Int) = D.C+j-post r D j i ∧ q.v = time r D j i := by
  obtain ⟨exactTest, _⟩ := covered.timing j i req
  obtain ⟨hb, hp, hh, hu, hv, hw⟩ := exactTest
  have hn : j ≠ 0 := by omega
  refine ⟨hb, hh, hu, hp, ?_, ?_, ?_⟩
  · simpa [request, Requests.normalized, width, later, hn] using hw
  · simpa [request, Requests.normalized, post, common, hn] using hv
  · simp [request, Requests.normalized, Requests.Test.request, time, post, common, hn]

theorem Inputs.parameters (src : Inputs r D j i a) (covered : Requests.Covered r D)
    (req : Requests.Required r j i) (hj : 1 ≤ j) :
    LinePrice.Parameters (request r D j i) (floor D j i) a (cap D i) (D.C+j) := by
  obtain ⟨_, height, offset, _⟩ := coordinates covered req hj
  have top : D.C ≤ ↑((r.b+2)/3 : Nat) := covered.shape.2.2.2.2.2.2.1
  exact ⟨src.lower, src.upper, Int.le_trans (cap_le covered req.2.1) top, height.symm, offset.symm⟩

def AtSite (r : Obstruction.Row) (D : Requests.Data) (j i : Nat) (a : Int) (h error : Nat) :=
  Delay r.b (D.C+j) (Matched.Group r i) (launch r D j i a) (time r D j i) h error

theorem Inputs.delay (src : Inputs r D j i a) (covered : Requests.Covered r D)
    (req : Requests.Required r j i) (hj : 1 ≤ j) :
    ∃ M : Nat, 0 < M ∧ ∀ h ≥ M+8, ∀ error : Nat, M*error ≤ r.b^h →
      AtSite r D j i a h error := by
  have params := src.parameters covered req hj
  obtain ⟨_, _, _, _, widthEq, _, timeEq⟩ := coordinates covered req hj
  obtain ⟨M, pos, bound⟩ := src.lines.delay (covered.timing j i req).2 params
  rw [widthEq, timeEq] at bound
  exact ⟨M, pos, bound⟩

/-- All nonzero blocks strictly below J which have survived the
combinatorial test. Block one uses every group. -/
def Delays (r : Obstruction.Row) (D : Requests.Data) (unit : Nat → Nat → Int)
    (h error : Nat) : Prop :=
  ∀ j i, 1 ≤ j → Requests.Required r j i → AtSite r D j i (unit j i) h error

variable {unit : Nat → Nat → Int}

theorem simultaneous (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (src : ∀ j i, 1 ≤ j → Requests.Required r j i → Inputs r D j i (unit j i)) :
    ∃ M : Nat, 0 < M ∧ ∀ h ≥ M+8, ∀ error : Nat, M*error ≤ r.b^h → Delays r D unit h error := by
  let P (pair : Nat × Nat) (m : Nat) := 1 ≤ pair.1 →
    ∀ h ≥ m+8, ∀ error : Nat, m*error ≤ r.b^h →
      AtSite r D pair.1 pair.2 (unit pair.1 pair.2) h error
  have one : ∀ pair ∈ Requests.sites r, Eventually (P pair) := by
    rintro ⟨j, i⟩ mem
    have req := (Requests.sites_iff hr).mp mem
    by_cases hj : 1 ≤ j
    · obtain ⟨M, _, lim⟩ := (src j i hj req).delay covered req hj
      refine ⟨M, ?_⟩
      intro m hm _ h hh err tiny
      exact lim h (by omega) err (Nat.le_trans (Nat.mul_le_mul_right _ hm) tiny)
    exact ⟨0, fun _ _ pos => False.elim (hj pos)⟩
  obtain ⟨N, all⟩ := Requests.eventually_all (Requests.sites r) one
  refine ⟨N+1, Nat.succ_pos _, ?_⟩
  intro h hh err tiny j i hj req
  exact all (N+1) (Nat.le_succ _) (j,i) ((Requests.sites_iff hr).mpr req) hj h hh err tiny

/-- Any error o(P) may be added to both the launch bound and deadline. -/
theorem eventual (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (src : ∀ j i, 1 ≤ j → Requests.Required r j i → Inputs r D j i (unit j i))
    {error : Nat → Nat} (small : ∀ m, Eventually fun h => m*error h ≤ r.b^h) :
    Eventually fun h => Delays r D unit h (error h) := by
  obtain ⟨M, _, bound⟩ := simultaneous hr covered src
  obtain ⟨N, tiny⟩ := small M
  exact ⟨N+M+8, fun h hh => bound h (by omega) _ (tiny h (by omega))⟩

theorem cubic_small {b : Nat} (hb : 2 ≤ b) (m : Nat) :
    Eventually fun h => m*(h^3+1) ≤ b^h := by
  let c := 2*m+1
  obtain ⟨n, fit⟩ := affine_pow hb (c*3) (c*3)
  refine ⟨n+n+n+1, ?_⟩
  intro h hh
  let k := h/3
  have big := fit k (by unfold k; omega)
  have hcell : c*h ≤ b^k := by
    have top := Nat.mul_le_mul_left c (by unfold k; omega : h ≤ 3*k+3)
    rw [Nat.mul_add, ← Nat.mul_assoc] at top
    omega
  have small := Nat.le_trans (Nat.le_mul_of_pos_left h (by unfold c; omega : 0 < c)) hcell
  have pos : 0 < h^3 := Nat.pow_pos (by omega)
  calc
    m*(h^3+1) ≤ m*(2*h^3) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ c*h^3 := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by unfold c; omega)
    _ = c*h*h*h := by rw [Nat.pow_succ, Nat.pow_two, ← Nat.mul_assoc, ← Nat.mul_assoc]
    _ ≤ b^k*b^k*b^k := Nat.mul_le_mul (Nat.mul_le_mul hcell small) small
    _ ≤ b^h := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by unfold k; omega)

theorem cubic_delays (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (src : ∀ j i, 1 ≤ j → Requests.Required r j i → Inputs r D j i (unit j i)) :
    Eventually fun h => Delays r D unit h (h^3+1) := by
  have := (Obstruction.row_radix hr).1
  exact eventual hr covered src (fun m => cubic_small (by omega) m)

end Classification.General.SiteTiming
