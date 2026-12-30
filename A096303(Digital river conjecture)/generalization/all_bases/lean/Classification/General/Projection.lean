import Classification.General.Chart
import Classification.General.Layout
import Classification.General.LeftBlock

/-! Projection of first hits from width bQ to Q in WeightedBridge §2.
Clock indices are absolute. All states are natural numbers, including
the first output that hits the target. The coefficient can be negative. -/
namespace Classification.General

def ExactPortion (b : Nat) (A : Int) (lo hi : Nat) (x : Nat → Nat) : Prop :=
  ∀ t, lo ≤ t → t < hi → (x (t+1) : Int) = Chart.positive b A t (x t)

def PortionPhase (b : Nat) (A : Int) (lo hi : Nat) (x : Nat → Nat) (p : Int) : Prop :=
  ∀ t, lo ≤ t → t ≤ hi → Chart.Normal b A ⟨t, ↑(x t)⟩ p

structure PortionHit (b : Nat) (A : Int) (P lo hi : Nat) (x : Nat → Nat) (τ w : Nat) : Prop where
  nonempty : lo < hi
  portion : ExactPortion b A lo hi x
  below : ∀ t, lo ≤ t → t < hi → x t < P
  clock : hi+τ = P
  hit : x hi = P+w

variable {b h P L E lo hi s τ w : Nat} {A p : Int} {x : Nat → Nat}

theorem ExactPortion.restrict (seg : ExactPortion b A lo hi x) {l u : Nat}
    (hl : lo ≤ l) (hu : u ≤ hi) : ExactPortion b A l u x :=
  fun t h1 h2 => seg t (Nat.le_trans hl h1) (Nat.lt_of_lt_of_le h2 hu)

theorem PortionPhase.restrict (phase : PortionPhase b A lo hi x p) {l u : Nat}
    (hl : lo ≤ l) (hu : u ≤ hi) : PortionPhase b A l u x p :=
  fun t h1 h2 => phase t (Nat.le_trans hl h1) (Nat.le_trans h2 hu)

theorem ExactPortion.growth (seg : ExactPortion b A lo hi x) (hb : 2 ≤ b)
    {t : Nat} (hl : lo ≤ t) (hu : t < hi) (small : x t < b^h) :
    x (t+1) ≤ x t + (b-1)*h + A.toNat := by
  have he := seg t hl hu
  unfold Chart.positive at he
  have := digits_power_bound hb small
  omega

/-- A single normalization at entry determines the label through the
entire exact portion, including its tentative output. -/
theorem ExactPortion.phase (seg : ExactPortion b A lo hi x) (hb : 2 ≤ b)
    (start : Chart.Normal b A ⟨lo, ↑(x lo)⟩ p) : PortionPhase b A lo hi x p := by
  have digit (n : Nat) : ((b-1 : Nat) : Int) ∣ (digits b n : Int) - n := by
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.ofNat_emod, ← Int.ofNat_emod,
        digits_mod hb]
  intro t ht ht'
  obtain ⟨i, rfl⟩ := Nat.le.dest ht
  clear ht
  induction i with
  | zero => exact start
  | succ i ih =>
    have prev := ih (by omega)
    have eq := seg (lo+i) (by omega) (by omega)
    unfold Chart.positive at eq
    have double : Chart.phase A ⟨lo+i+1, ↑(x (lo+i+1))⟩ % ↑(b-1) =
        (2 * Chart.phase A ⟨lo+i, ↑(x (lo+i))⟩) % ↑(b-1) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      rw [show Chart.phase A ⟨lo+i+1, ↑(x (lo+i+1))⟩ - 2 * Chart.phase A ⟨lo+i, ↑(x (lo+i))⟩ =
          ((digits b (x (lo+i)) : Int)-x (lo+i)) - ((digits b (lo+i) : Int)-↑(lo+i)) by
            simp only [Chart.phase]; omega]
      exact Int.dvd_sub (digit _) (digit _)
    rw [show lo+i.succ = lo+i+1 by omega]
    unfold Chart.Normal at prev ⊢
    rw [double, Int.mul_emod, prev, ← Int.mul_emod]
    dsimp only
    rw [Int.pow_succ, Int.mul_comm _ 2, Int.mul_assoc]

/-- At any fixed order the pairs have an elementary finite bound. -/
theorem PortionHit.bounds (hit : PortionHit b A (b^h) lo hi x τ w) (hb : 2 ≤ b) :
    τ < b^h ∧ w ≤ (b-1)*h + A.toNat := by
  have := hit.nonempty
  have := hit.clock
  have := hit.hit
  have low : lo ≤ hi-1 := by omega
  have high : hi-1 < hi := by omega
  have below := hit.below _ low high
  have bound := hit.portion.growth hb low high below
  rw [show hi-1+1 = hi by omega] at bound
  omega

namespace Projection

def cut (L : Nat) (x : Nat → Nat) (t : Nat) := x (L+t)-L

def pivot (b h : Nat) := (b-1)*b^h

theorem width (hb : 2 ≤ b) (h : Nat) : pivot b h + b^h = b^(h+1) := by
  rw [pivot, ← Nat.succ_mul, show (b-1).succ = b by omega, Nat.mul_comm, Nat.pow_succ]

/-- The last contiguous portion staying at or above the pivot. -/
structure Suffix (L E lo hi s : Nat) (x : Nat → Nat) : Prop where
  start : max lo L ≤ s
  nonempty : s < hi
  begin : s = max lo L ∨ (max lo L < s ∧ x (s-1) < L)
  above : ∀ t, s ≤ t → t ≤ hi → L ≤ x t
  inherited : x s ≤ L+E

theorem Suffix.initial (h : Suffix L E lo hi s x) : cut L x (s-L) ≤ E := by
  have := h.start
  have := h.inherited
  rw [cut, Nat.add_sub_of_le (by omega : L ≤ s)]
  omega

private theorem last_above (hl : lo ≤ hi) (hx : L ≤ x hi) :
    ∃ s, lo ≤ s ∧ s ≤ hi ∧ (s = lo ∨ (lo < s ∧ x (s-1) < L)) ∧
      ∀ t, s ≤ t → t ≤ hi → L ≤ x t := by
  induction hi with
  | zero =>
    refine ⟨0, hl, Nat.le_refl _, .inl (by omega), ?_⟩
    intro t _ ht
    rwa [show t = 0 by omega]
  | succ n ih =>
    by_cases hstart : n+1 = lo
    · refine ⟨n+1, hl, Nat.le_refl _, .inl hstart, ?_⟩
      intro t ht ht'
      rwa [show t = n+1 by omega]
    by_cases prev : x n < L
    · refine ⟨n+1, hl, Nat.le_refl _, .inr ⟨by omega, prev⟩, ?_⟩
      intro t ht ht'
      rwa [show t = n+1 by omega]
    obtain ⟨s, hs, hs', start, above⟩ := ih (by omega) (by omega)
    refine ⟨s, hs, by omega, start, ?_⟩
    intro t ht ht'
    by_cases he : t = n+1
    · rwa [he]
    exact above t ht (by omega)

end Projection

open Projection

/-- Subtract the same high digits from the clock and state. The output
at the last update may exceed the cell width. -/
theorem ExactPortion.matched (seg : ExactPortion b A lo hi x) (hb : 2 ≤ b)
    {d : Nat} (hL : L = d*b^h) (start : L ≤ lo) (stop : hi ≤ L+b^h)
    (above : ∀ t, lo ≤ t → t ≤ hi → L ≤ x t)
    (below : ∀ t, lo ≤ t → t < hi → x t < L+b^h) :
    ExactPortion b A (lo-L) (hi-L) (cut L x) := by
  intro t ht ht'
  have low : lo ≤ L+t := by omega
  have high : L+t < hi := by omega
  have h0 := above _ low (Nat.le_of_lt high)
  have h1 := above (L+t+1) (by omega) high
  have h2 := below _ low high
  have state : digits b (x (L+t)) = digits b d + digits b (x (L+t)-L) := by
    have e := digits_prefix hb d h (x (L+t)-L) (by omega)
    rwa [← hL, Nat.add_sub_of_le h0] at e
  have clock : digits b (L+t) = digits b d + digits b t := by
    have e := digits_prefix hb d h t (by omega)
    rwa [← hL] at e
  have eq := seg _ low high
  rw [Chart.positive, state, clock] at eq
  rw [Chart.positive, cut, cut, show L+(t+1) = L+t+1 by omega]
  omega

theorem PortionPhase.matched (phase : PortionPhase b A lo hi x p)
    (start : L ≤ lo) (stop : L ≤ hi) (above : ∀ t, lo ≤ t → t ≤ hi → L ≤ x t) :
    PortionPhase b A (lo-L) (hi-L) (cut L x) ((2 : Int)^L*p) := by
  intro t ht ht'
  have low : lo ≤ L+t := by omega
  have high : L+t ≤ hi := by omega
  have := above _ low high
  have same : Chart.phase A ⟨t, ↑(cut L x t)⟩ = Chart.phase A ⟨L+t, ↑(x (L+t))⟩ := by
    simp only [Chart.phase, cut]
    omega
  have h := phase _ low high
  unfold Chart.Normal at h ⊢
  rw [same, h]
  dsimp only
  have pow : (2 : Int)^(L+t) = (2 : Int)^t*2^L := by
    have := congrArg (fun n : Nat => (n : Int)) (show (2 : Nat)^(L+t) = 2^t*2^L by
      rw [Nat.add_comm L, Nat.pow_add])
    dsimp only at this
    simpa only [Int.ofNat_mul, Int.natCast_pow, Int.ofNat_two] using this
  rw [pow, Int.mul_assoc]

/-- The inherited height is needed only at the beginning of the last
cell. On a later crossing of the pivot it follows from the digit bound.
The crossing itself cannot already be the hit since E is below Q. -/
theorem PortionHit.last_suffix (hit : PortionHit b A (b^(h+1)) lo hi x τ w) (hb : 2 ≤ b)
    (late : pivot b h < hi)
    (entry : x (max lo (pivot b h)) ≤ pivot b h + E)
    (jump : (b-1)*(h+1)+A.toNat ≤ E) (small : E < b^h) :
    ∃ s : Nat, Suffix (pivot b h) E lo hi s x := by
  have span := width hb h
  have := hit.nonempty
  have endpt := hit.hit
  obtain ⟨s, hs, hs', start, above⟩ := last_above (by omega : max lo (pivot b h) ≤ hi)
    (by omega : pivot b h ≤ x hi)
  have bound : x s ≤ pivot b h + E := by
    rcases start with he | ⟨gt, below⟩
    · rwa [he]
    have increase := hit.portion.growth hb (by omega : lo ≤ s-1) (by omega)
      (by omega : x (s-1) < b^(h+1))
    rw [show s-1+1 = s by omega] at increase
    omega
  have strict : s < hi := by
    by_cases he : s = hi
    · rw [he] at bound
      omega
    omega
  exact ⟨s, hs, strict, start, above, bound⟩

theorem PortionHit.project_suffix (hit : PortionHit b A (b^(h+1)) lo hi x τ w)
    (hb : 2 ≤ b) (suffix : Suffix (pivot b h) E lo hi s x) :
    PortionHit b A (b^h) (s-pivot b h) (hi-pivot b h) (cut (pivot b h) x) τ w := by
  have span := width hb h
  have start := suffix.start
  have stop := suffix.nonempty
  have hc := hit.clock
  refine ⟨by omega, ?_, ?_, by omega, ?_⟩
  · apply (hit.portion.restrict (by omega : lo ≤ s) (Nat.le_refl _)).matched hb
      (d := b-1) (L := pivot b h) rfl (by omega) (by omega) suffix.above
    intro t ht ht'
    rw [span]
    exact hit.below _ (by omega) ht'
  · intro t ht ht'
    have := hit.below (pivot b h+t) (by omega) (by omega)
    unfold cut
    omega
  · rw [cut, Nat.add_sub_of_le (by omega : pivot b h ≤ hi), hit.hit]
    omega

/-- The same lead and overshoot, with a bounded low entry at arbitrary
clock. The optional phase is carried separately by `Suffix.phase`. -/
theorem PortionHit.project (hit : PortionHit b A (b^(h+1)) lo hi x τ w) (hb : 2 ≤ b)
    (late : pivot b h < hi)
    (entry : x (max lo (pivot b h)) ≤ pivot b h + E)
    (jump : (b-1)*(h+1)+A.toNat ≤ E) (small : E < b^h) :
    ∃ s : Nat, Suffix (pivot b h) E lo hi s x ∧
      PortionHit b A (b^h) (s-pivot b h) (hi-pivot b h) (cut (pivot b h) x) τ w ∧
      cut (pivot b h) x (s-pivot b h) ≤ E := by
  obtain ⟨s, suffix⟩ := hit.last_suffix hb late entry jump small
  exact ⟨s, suffix, hit.project_suffix hb suffix, suffix.initial⟩

/-- No earlier-cell estimate is required when the original portion
already starts in the last clock cell. -/
theorem PortionHit.project_late (hit : PortionHit b A (b^(h+1)) lo hi x τ w) (hb : 2 ≤ b)
    (late : pivot b h ≤ lo) (entry : x lo ≤ pivot b h + E)
    (jump : (b-1)*(h+1)+A.toNat ≤ E) (small : E < b^h) :
    ∃ s : Nat, Suffix (pivot b h) E lo hi s x ∧
      PortionHit b A (b^h) (s-pivot b h) (hi-pivot b h) (cut (pivot b h) x) τ w ∧
      cut (pivot b h) x (s-pivot b h) ≤ E := by
  have := hit.nonempty
  exact hit.project hb (by omega) (by rwa [Nat.max_eq_left late]) jump small

namespace Projection

theorem Suffix.phase (sf : Suffix L E lo hi s x) (hp : PortionPhase b A lo hi x p) :
    PortionPhase b A (s-L) (hi-L) (cut L x) ((2 : Int)^L*p) := by
  have := sf.start
  have := sf.nonempty
  exact (hp.restrict (by omega : lo ≤ s) (Nat.le_refl _)).matched (by omega) (by omega) sf.above

abbrev Restriction := Nat → Nat → (Nat → Nat) → Prop

def Phases (b : Nat) (A : Int) (allowed : Int → Prop) : Restriction :=
  fun lo hi x => ∃ p, allowed p ∧ PortionPhase b A lo hi x p

def Closed (b h E : Nat) (keep : Restriction) : Prop :=
  ∀ {lo hi s : Nat} {x : Nat → Nat}, keep lo hi x → Suffix (pivot b h) E lo hi s x →
    keep (s-pivot b h) (hi-pivot b h) (cut (pivot b h) x)

theorem closed_phases {allowed : Int → Prop}
    (stable : ∀ p, allowed p → allowed ((2 : Int)^pivot b h*p)) :
    Closed b h E (Phases b A allowed) := by
  rintro lo hi s x ⟨p, ok, phase⟩ sf
  exact ⟨_, stable p ok, sf.phase phase⟩

/-- Keep arbitrary entry clocks and any prescribed restriction, for
example one normalized phase class. -/
def Pair (b : Nat) (A : Int) (entry : Nat → Nat) (keep : Restriction) (h τ w : Nat) : Prop :=
  ∃ lo hi x, PortionHit b A (b^h) lo hi x τ w ∧ x lo ≤ entry h ∧ keep lo hi x

variable {entry : Nat → Nat} {keep : Restriction} {N : Nat}

/-- The comparison estimates needed beyond the exact digit identities.
Late entries are handled directly, so only earlier starts require an
inherited bound at the pivot clock. -/
structure CellEstimate (b : Nat) (A : Int) (entry : Nat → Nat) (keep : Restriction)
    (h : Nat) : Prop where
  late : ∀ {lo hi x τ w}, PortionHit b A (b^(h+1)) lo hi x τ w →
    x lo ≤ entry (h+1) → keep lo hi x → pivot b h < hi
  inherited : ∀ {lo hi x τ w}, PortionHit b A (b^(h+1)) lo hi x τ w →
    x lo ≤ entry (h+1) → keep lo hi x → lo < pivot b h → x (pivot b h) ≤ pivot b h + entry h

theorem Pair.project (hit : Pair b A entry keep (h+1) τ w) (hb : 2 ≤ b)
    (est : CellEstimate b A entry keep h) (closed : Closed b h (entry h) keep)
    (jump : (b-1)*(h+1)+A.toNat ≤ entry h) (small : entry h < b^h)
    (fit : entry (h+1) ≤ pivot b h + entry h) : Pair b A entry keep h τ w := by
  obtain ⟨lo, hi, x, p, init, ok⟩ := hit
  have start : x (max lo (pivot b h)) ≤ pivot b h + entry h := by
    by_cases early : lo < pivot b h
    · rw [Nat.max_eq_right (Nat.le_of_lt early)]
      exact est.inherited p init ok early
    rw [Nat.max_eq_left (by omega : pivot b h ≤ lo)]
    omega
  obtain ⟨s, suffix, low, bound⟩ := p.project hb (est.late p init ok) start jump small
  exact ⟨_, _, _, low, bound, closed ok suffix⟩

def Nested (b : Nat) (A : Int) (entry : Nat → Nat) (keep : Restriction) (N : Nat) : Prop :=
  ∀ h ≥ N, ∀ τ w, Pair b A entry keep (h+1) τ w → Pair b A entry keep h τ w

theorem Nested.descend (nest : Nested b A entry keep N) (hh : N ≤ h)
    (hit : Pair b A entry keep h τ w) : Pair b A entry keep N τ w := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hh
  clear hh
  induction d with
  | zero => exact hit
  | succ d ih => exact ih (nest _ (by omega : N ≤ N+d) τ w hit)

/-- A single small order suffices for the uniform rectangle. -/
theorem Nested.bounds (nest : Nested b A entry keep N) (hb : 2 ≤ b)
    (hh : N ≤ h) (hit : Pair b A entry keep h τ w) :
    τ < b^N ∧ w ≤ (b-1)*N+A.toNat := by
  obtain ⟨_, _, _, p, _⟩ := nest.descend hh hit
  exact p.bounds hb

/-- Positive lead is a separate comparison input. It suffices to exclude
deadline hits at the one fixed order to which all larger ones project. -/
def PositiveAt (b : Nat) (A : Int) (entry : Nat → Nat) (keep : Restriction) (h : Nat) : Prop :=
  ∀ τ w, Pair b A entry keep h τ w → 1 ≤ τ

def Window (b : Nat) (A : Int) (entry : Nat → Nat) (keep : Restriction) (N T W : Nat) : Prop :=
  ∀ h ≥ N, ∀ τ w, Pair b A entry keep h τ w → 1 ≤ τ ∧ τ ≤ T ∧ w ≤ W

theorem Nested.window (nest : Nested b A entry keep N) (hb : 2 ≤ b)
    (positive : PositiveAt b A entry keep N) :
    Window b A entry keep N (b^N) ((b-1)*N+A.toNat) := by
  intro h hh τ w p
  obtain ⟨ht, hw⟩ := nest.bounds hb hh p
  exact ⟨positive τ w (nest.descend hh p), Nat.le_of_lt ht, hw⟩

def square (h : Nat) : Nat := h*h

/-- Fresh crossings and later starts satisfy the required bounds for
the polynomial allowance h² at all sufficiently large heights. -/
theorem square_room (hb : 2 ≤ b) (A : Int) :
    ∃ N : Nat, ∀ h ≥ N, (b-1)*(h+1)+A.toNat ≤ square h ∧
      square h < b^h ∧ square (h+1) ≤ pivot b h + square h := by
  obtain ⟨n, big⟩ := affine_pow hb 2 2
  refine ⟨n+n+b+A.toNat, ?_⟩
  intro h hh
  have hl : h+1 < b^(h/2) := by have := big (h/2) (by omega); omega
  have hr : h+1 < b^(h-h/2) := by have := big (h-h/2) (by omega); omega
  have hp := Nat.mul_lt_mul_of_lt_of_lt hl hr
  rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : h/2 ≤ h)] at hp
  have above : b^h ≤ pivot b h := Nat.le_mul_of_pos_left _ (by omega : 0 < b-1)
  have : h*h ≤ (h+1)*(h+1) := Nat.mul_le_mul (Nat.le_succ h) (Nat.le_succ h)
  have hs := Nat.mul_le_mul_right h (by omega : b-1+1 ≤ h)
  rw [Nat.succ_mul] at hs
  unfold square
  rw [Nat.mul_succ (b-1)]
  omega

theorem square_nested (hb : 2 ≤ b)
    (est : ∀ h ≥ N, CellEstimate b A square keep h)
    (closed : ∀ h ≥ N, Closed b h (square h) keep) :
    ∃ n ≥ N, Nested b A square keep n := by
  obtain ⟨m, fit⟩ := square_room hb A
  refine ⟨N+m, by omega, ?_⟩
  intro h hh τ w hit
  obtain ⟨jump, small, room⟩ := fit h (by omega)
  exact hit.project hb (est h (by omega)) (closed h (by omega)) jump small room

/-- Uniform hit rectangle conditional only on the stated cell estimates,
the preservation of admissible portions, and the positive-lead test. -/
theorem square_window (hb : 2 ≤ b)
    (est : ∀ h ≥ N, CellEstimate b A square keep h)
    (closed : ∀ h ≥ N, Closed b h (square h) keep)
    (positive : ∀ h ≥ N, PositiveAt b A square keep h) :
    ∃ n T W : Nat, Window b A square keep n T W := by
  obtain ⟨n, hn, nest⟩ := square_nested hb est closed
  exact ⟨n, _, _, nest.window hb (positive n hn)⟩

end Projection
end Classification.General
