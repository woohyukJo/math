import Classification.General.TimingDeficit
import Classification.General.TimingClamp

/-! A strict delay at a timing site from approximate line bounds on
actual clipped running records. Both the starting height and the clock
deadline may have a positive error, uniform over all portions. -/
namespace Classification.General.SiteTiming

open Mass Mass.Slack

structure Path (b k : Nat) (A : Int) (allow : Int → Prop) where
  lo : Nat
  hi : Nat
  τ : Nat
  w : Nat
  x : Nat → Nat
  p : Int
  hit : PortionHit b A (b^(8+k)) lo hi x τ w
  ok : allow p
  phase : PortionPhase b A lo hi x p

variable {b k : Nat} {A d a t : Int} {allow : Int → Prop} {q : Request}

def Path.sample (path : Path b k A allow) := portionSample b k path.lo path.hi path.x

theorem Path.zero (path : Path b k A allow) : path.sample 0 = path.x path.lo := by
  rw [sample, portionSample, Nat.zero_mul, path.hit.record_zero]

theorem Path.mono (path : Path b k A allow) {s t : Nat} (le : s ≤ t) :
    path.sample s ≤ path.sample t := path.hit.record_mono (Nat.mul_le_mul_right _ le)

theorem Path.bound (path : Path b k A allow) (s : Nat) :
    path.sample s ≤ b^(8+k) := path.hit.record_bound _

/-- No line is required at any extra weight, and a different line may
work for each cut of each actual sampled path. -/
structure Lines (q : Request) (d a A : Int) (depth : Nat → Nat) (f : Nat → Nat → Nat) : Prop where
  single : ∀ s ∈ scalarCases, s.req = q →
    LinePrice.Approximable q s.z d a A depth f 0 (deadline q)
  many : ∀ c ∈ intervalCases, c.req = q → LinePrice.ApproxCuts q d a A depth f 0 c.cuts

def Comparison (q : Request) (d a A : Int) (allow : Int → Prop) : Prop :=
  ∀ (depth : Nat → Nat) (path : ∀ n, Path q.b (depth n) A allow),
    (∀ n, n ≤ depth n) →
    Vanishing (fun n => (path n).x (path n).lo) (fun n => start q (a-d).toNat (depth n))
      (fun n => q.b^(8+depth n)) →
    Lines q d a A depth (fun n => (path n).sample)

theorem Comparison.sampled (src : Comparison q d a A allow)
    (params : LinePrice.Parameters q d a t A)
    {depth : Nat → Nat} {path : ∀ n, Path q.b (depth n) A allow}
    (deep : ∀ n, n ≤ depth n)
    (init : Vanishing (fun n => (path n).x (path n).lo) (fun n => start q (a-d).toNat (depth n))
      (fun n => q.b^(8+depth n))) :
    LinePrice.Sampled q d a t A depth (fun n => (path n).sample) := by
  have lines := src depth path deep init
  refine ⟨params, ?_, ⟨0, fun n _ _ le => (path n).mono le⟩,
    ⟨0, fun n _ => (path n).bound _⟩, lines.single, lines.many⟩
  simpa only [Path.zero] using init

/-- The same reciprocal tolerance applies to positive entry and timing
errors. A diagonal sequence of hypothetical violations would make the
record approach the top at the deadline, contradicting the mass test. -/
theorem Comparison.separated (src : Comparison q d a A allow) (listed : q ∈ timingRequests)
    (params : LinePrice.Parameters q d a t A) :
    ∃ M : Nat, 0 < M ∧ ∀ k ≥ M, ∀ path : Path q.b k A allow,
      M*(path.x path.lo - start q (a-d).toNat k) ≤ q.b^(8+k) →
      q.b^(8+k) < M*(path.hi - deadline q*q.b^k) := by
  apply Classical.byContradiction
  intro fails
  have bad (n : Nat) : ∃ k ≥ n+1, ∃ path : Path q.b k A allow,
      (n+1)*(path.x path.lo-start q (a-d).toNat k) ≤ q.b^(8+k) ∧
      (n+1)*(path.hi-deadline q*q.b^k) ≤ q.b^(8+k) := by
    apply Classical.byContradiction
    intro none
    apply fails
    refine ⟨n+1, Nat.succ_pos _, ?_⟩
    intro k hk path low
    exact Nat.lt_of_not_ge (fun h => none ⟨k, hk, path, low, h⟩)
  obtain ⟨depth, hd⟩ := Classical.axiomOfChoice bad
  obtain ⟨path, badPath⟩ := Classical.axiomOfChoice (fun n => (hd n).2)
  have deep (n : Nat) : n ≤ depth n := Nat.le_of_succ_le (hd n).1
  have small : Vanishing (fun n => (path n).x (path n).lo)
      (fun n => start q (a-d).toNat (depth n)) (fun n => q.b^(8+depth n)) := by
    intro m
    refine ⟨m, ?_⟩
    intro n hn
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : m ≤ n+1)) (badPath n).1
  have hb := (timing_margins listed).shape.1
  have near : AtTop q depth (fun n => (path n).sample) := by
    intro p
    obtain ⟨N, close⟩ := PortionHit.near_deadline (by omega : 3 ≤ q.b) A p
    refine ⟨N, ?_⟩
    intro n hn
    have := deep n
    exact Nat.le_of_lt (close (by omega : N ≤ 8+depth n) (path n).hit
      (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : N ≤ n+1)) (badPath n).2))
  exact no_approach near (by omega) deep (fun n => (path n).bound) listed
    (src.sampled params deep small)

/-- Physical first hits at order h. The two widths are in units of
b^(h-1), and error is in the original integer units. -/
def Delay (b : Nat) (A : Int) (allow : Int → Prop) (width time h error : Nat) : Prop :=
  ∀ {lo hi : Nat} {x : Nat → Nat} {τ w : Nat} {p : Int},
    PortionHit b A (b^h) lo hi x τ w → x lo ≤ width*b^(h-1)+error →
    allow p → PortionPhase b A lo hi x p → time*b^(h-1)+error < hi

theorem Comparison.delay (src : Comparison q d a A allow) (listed : q ∈ timingRequests)
    (params : LinePrice.Parameters q d a t A) :
    ∃ M : Nat, 0 < M ∧ ∀ h ≥ M+8, ∀ error : Nat, M*error ≤ q.b^h →
      Delay q.b A allow ((a-d).toNat+q.w) q.v h error := by
  obtain ⟨M, pos, separated⟩ := src.separated listed params
  refine ⟨M, pos, ?_⟩
  intro h hh error tiny lo hi x τ w p hit init ok phase
  let k := h-8
  have height : 8+k = h := by unfold k; omega
  have size : 7+k = h-1 := by omega
  have launch : start q (a-d).toNat k = ((a-d).toNat+q.w)*q.b^(h-1) := by
    rw [start, lift, Nat.mul_assoc, ← Nat.pow_add, size]
  have finish : deadline q*q.b^k = q.v*q.b^(h-1) := by
    rw [deadline, Nat.mul_assoc, ← Nat.pow_add, size]
  let path : Path q.b k A allow := ⟨lo, hi, τ, w, x, p, by rwa [height], ok, phase⟩
  have low : M*(path.x path.lo - start q (a-d).toNat k) ≤ q.b^(8+k) := by
    rw [height, launch]
    apply Nat.le_trans _ tiny
    exact Nat.mul_le_mul_left M (by dsimp only [path]; omega)
  have high := separated k (by omega) path low
  rw [height, finish] at high
  apply Nat.lt_of_not_ge
  intro early
  have excess : path.hi-q.v*q.b^(h-1) ≤ error := by dsimp only [path]; omega
  exact Nat.not_le_of_gt high (Nat.le_trans (Nat.mul_le_mul_left M excess) tiny)

end Classification.General.SiteTiming
