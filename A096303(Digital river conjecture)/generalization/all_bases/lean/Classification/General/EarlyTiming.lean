import Classification.General.TimingPortion
import Classification.General.MatchedCells
import Classification.General.LimitPrice

/-! Application of the timing table at block zero. The approximation
hypotheses concern only samples of actual first hits, only the listed
weights, and only the cuts used by their certificates. -/
namespace Classification.General.EarlyTiming

open Mass Mass.Slack

/-- A clipped running record sampled on the eight-digit timing grid.
Before extension the input may start at any clock through the target. -/
def HitSample (b k : Nat) (A : Int) (allow : Int → Prop) (f : Nat → Nat) : Prop :=
  ∃ (lo hi τ w : Nat) (x : Nat → Nat) (p : Int),
    PortionHit b A (b^(8+k)) lo hi x τ w ∧ x lo ≤ b^(7+k) ∧
    allow p ∧ PortionPhase b A lo hi x p ∧ f = portionSample b k lo hi x

variable {b k u v : Nat} {A d t : Int} {allow : Int → Prop} {f : Nat → Nat}

theorem HitSample.initial (sample : HitSample b k A allow f) : f 0 ≤ b^(7+k) := by
  obtain ⟨_, _, _, _, _, _, hit, init, _, _, rfl⟩ := sample
  rwa [portionSample, Nat.zero_mul, hit.record_zero]

theorem HitSample.bound (sample : HitSample b k A allow f) (s : Nat) : f s ≤ b^(8+k) := by
  obtain ⟨_, _, _, _, _, _, hit, _, _, _, rfl⟩ := sample
  exact hit.record_bound _

theorem HitSample.mono (sample : HitSample b k A allow f) (le : u ≤ v) : f u ≤ f v := by
  obtain ⟨_, _, _, _, _, _, hit, _, _, _, rfl⟩ := sample
  exact hit.record_mono (Nat.mul_le_mul_right _ le)

/-- Between any two samples that increase there is a genuine, phased
segment whose gain covers the increase. -/
theorem HitSample.segment (sample : HitSample b k A allow f) (rise : f u < f v) :
    ∃ (l r : Nat) (x : Nat → Nat) (p : Int), u*b^k ≤ l ∧ l < r ∧ r ≤ v*b^k ∧
      x l ≤ f u ∧ f v ≤ x r ∧ ExactPortion b A l r x ∧
      allow p ∧ PortionPhase b A l r x p ∧ ∀ t, l ≤ t → t < r → x t < b^(8+k) := by
  obtain ⟨lo, hi, τ, w, x, p, hit, _, ok, phase, rfl⟩ := sample
  obtain ⟨l, r, left, lt, right, low, high, start, finish, exactSeg, below⟩ :=
    hit.sample_segment rise
  exact ⟨l, r, x, p, left, lt, right, start, finish, exactSeg,
    ok, phase.restrict low high, below⟩

/-- The only analytic input to the timing comparison. -/
structure Lines (q : Request) (d A : Int) (depth : Nat → Nat) (f : Nat → Nat → Nat) : Prop where
  single : ∀ s ∈ scalarCases, s.req = q →
    LinePrice.Approximable q s.z d d A depth f 0 (deadline q)
  many : ∀ c ∈ intervalCases, c.req = q → LinePrice.ApproxCuts q d d A depth f 0 c.cuts

def Comparison (q : Request) (d A : Int) (allow : Int → Prop) : Prop :=
  ∀ (depth : Nat → Nat) (f : Nat → Nat → Nat), (∀ n, n ≤ depth n) →
    (∀ n, HitSample q.b (depth n) A allow (f n)) → Lines q d A depth f

variable {q : Request} {depth : Nat → Nat} {samples : Nat → Nat → Nat}

theorem Lines.sampled (lines : Lines q d A depth samples)
    (params : LinePrice.Parameters q d d t A) (unit : q.w = 1)
    (actual : ∀ n, HitSample q.b (depth n) A allow (samples n)) :
    LinePrice.Sampled q d d t A depth samples := by
  refine ⟨params, ?_, ?_, ?_, lines.single, lines.many⟩
  · intro E
    refine ⟨0, ?_⟩
    intro n _
    have he : start q (d-d).toNat (depth n) = q.b^(7+depth n) := by
      simp [start, lift, unit, Nat.pow_add]
    dsimp only
    rw [he, Nat.sub_eq_zero_of_le (actual n).initial, Nat.mul_zero]
    exact Nat.zero_le _
  · exact ⟨0, fun n _ _ le => (actual n).mono le⟩
  · exact ⟨0, fun n _ => (actual n).bound _⟩

/-- If no uniform threshold worked, choose a violating sample of depth
at least n for each n. The eventual no-hit theorem contradicts this
sequence even when convergence depends on the sequence and the cut. -/
theorem Comparison.uniform (src : Comparison q d A allow) (listed : q ∈ timingRequests)
    (params : LinePrice.Parameters q d d t A) (unit : q.w = 1) :
    ∃ N : Nat, ∀ k ≥ N, ∀ f : Nat → Nat, HitSample q.b k A allow f →
      f (deadline q) < q.b^(8+k) := by
  apply Classical.byContradiction
  intro fails
  have bad (n : Nat) : ∃ k ≥ n, ∃ f : Nat → Nat,
      HitSample q.b k A allow f ∧ ¬ f (deadline q) < q.b^(8+k) := by
    apply Classical.byContradiction
    intro none
    apply fails
    refine ⟨n, ?_⟩
    intro k hk f sample
    exact Classical.byContradiction fun h => none ⟨k, hk, f, sample, h⟩
  obtain ⟨depth, hd⟩ := Classical.axiomOfChoice bad
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (fun n => (hd n).2)
  have actual (n : Nat) := (hf n).1
  have lines := src depth f (fun n => (hd n).1) actual
  obtain ⟨N, ok⟩ := (lines.sampled params unit actual).no_hit listed
  exact (hf N).2 (ok N (Nat.le_refl _) (deadline q) (Nat.le_refl _))

/-- Translate from the eight-digit sample clock to the physical cutoff
(A+2-d)·b^r at target b^(r+1). -/
theorem Comparison.early (src : Comparison q d A allow) (listed : q ∈ timingRequests)
    (params : LinePrice.Parameters q d d t A) (unit : q.w = 1) (clock : q.v = (A+2-d).toNat) :
    ∃ N : Nat, ∀ r ≥ N, Matched.Early q.b r A d allow := by
  have base := (timing_margins listed).shape.1
  obtain ⟨n, uniform⟩ := src.uniform listed params unit
  obtain ⟨m, fit⟩ := Matched.eventual_room (by omega : 2 ≤ q.b) A 1
  refine ⟨n+7+m, ?_⟩
  intro r hr lo hi x τ w p hit init ok phase
  let k := r-7
  have hk : n ≤ k := by unfold k; omega
  have scale : 7+k = r := by unfold k; omega
  have size : 8+k = r+1 := by omega
  have first : PortionHit q.b A (q.b^(8+k)) lo hi x τ w := by rwa [size]
  have small : x lo ≤ q.b^(7+k) := by
    rw [scale]
    exact Nat.le_trans init (Nat.le_of_lt (fit r (by omega)).1)
  have sample : HitSample q.b k A allow (portionSample q.b k lo hi x) :=
    ⟨lo, hi, τ, w, x, p, first, small, ok, phase, rfl⟩
  have upper := uniform k hk _ sample
  apply Nat.lt_of_not_ge
  intro reached
  have before : hi ≤ deadline q * q.b^k := by
    rwa [deadline, clock, Nat.mul_assoc, ← Nat.pow_add, scale]
  exact (Nat.ne_of_lt upper) (first.record_end before)

abbrev request (r : Obstruction.Row) (D : Requests.Data) (i : Nat) : Request :=
  (Requests.normalized r D 0 i).request

/-- On the cap branch block zero uses the common lower floor. -/
def floor (D : Requests.Data) (i : Nat) : Int :=
  if D.cap.isSome then D.floorMin else D.floor[i]?.getD 0

def cap (D : Requests.Data) (i : Nat) : Int := D.cap.getD (D.floor[i]?.getD 0)

def ForGroup (r : Obstruction.Row) (D : Requests.Data) (i : Nat) : Prop :=
  Comparison (request r D i) (floor D i) D.C (Matched.Group r i)

variable {r : Obstruction.Row} {D : Requests.Data} {i : Nat}

/-- Exactness before the conversion to natural numbers supplies both
signed differences, and request validity orders the cap and the floor. -/
theorem parameters (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (hi : i < r.groups) :
    LinePrice.Parameters (request r D i) (floor D i) (floor D i) (cap D i) D.C ∧
    (request r D i).w = 1 ∧ (request r D i).v = (D.C+2-floor D i).toNat ∧
    request r D i ∈ timingRequests := by
  have req := Requests.Required.early hr (by decide : 0 < 2) hi
  obtain ⟨exactTest, listed⟩ := covered.timing 0 i req
  have height : ((request r D i).h : Int) = cap D i - floor D i := by
    simpa [request, Requests.normalized, cap, floor] using exactTest.2.2.1
  have offset : ((request r D i).u : Int) = D.C - floor D i := by
    simpa [request, Requests.normalized, floor] using exactTest.2.2.2.1
  have capOK : D.C ≤ ↑((r.b+2)/3 : Nat) := covered.shape.2.2.2.2.2.2.1
  have order : (request r D i).h ≤ (request r D i).u := (timing_margins listed).shape.2.2.1
  refine ⟨⟨Int.le_refl _, by omega, ?_, height.symm, offset.symm⟩, rfl, ?_, listed⟩
  · change cap D i ≤ ↑((r.b+2)/3 : Nat)
    omega
  · simp [request, Requests.normalized, Requests.Test.request, floor]

/-- The block-zero certificate gives the early exclusion on this group
under the explicit sampled line comparisons. -/
theorem group_early (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (hi : i < r.groups) (src : ForGroup r D i) :
    ∃ N : Nat, ∀ n ≥ N, Matched.Early r.b n D.C (floor D i) (Matched.Group r i) := by
  obtain ⟨param, unit, clock, listed⟩ := parameters hr covered hi
  exact Comparison.early src listed param unit clock

theorem group_inputs (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (hi : i < r.groups) (src : ForGroup r D i) {K : Nat}
    (peak : Matched.PeakAt r.b (floor D i-1) K (Matched.Group r i)) :
    Matched.GroupInputs r D.C i := by
  obtain ⟨N, early⟩ := group_early hr covered hi src
  exact Matched.GroupInputs.of_top hr peak early

/-- Combine the timing and one-coefficient peak hypotheses with the
exact projection and terminal signed mark. -/
theorem capture (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (src : ∀ i < r.groups, ForGroup r D i)
    (peak : ∀ i < r.groups, ∃ K, Matched.PeakAt r.b (floor D i-1) K (Matched.Group r i)) :
    ∃ n T W : Nat, ∀ h ≥ n, ∀ {e d0 Y x k : Nat},
      BridgeBoundary r.b e d0 h Y D.C →
      (2^k*r.x+(x+e)) % (r.b-1) = 0 → FiniteEntrance.FreshMark r.b e h Y x D.C →
      EarlyHit r.b e (r.b^h) Y T W x := by
  apply FiniteEntrance.eventual_capture_of_groups hr covered.shape.2.2.2.2.2.2.1
  intro i hi
  obtain ⟨K, top⟩ := peak i hi
  exact group_inputs hr covered hi (src i hi) top

end Classification.General.EarlyTiming
