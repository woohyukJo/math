import Classification.General.PeakSkip

/-! Compose explicit and skipped reference cells on the absolute clock.
At a boundary the following word only has to dominate admissible outputs
of the preceding word. This permits a reset within the progression. -/

namespace Classification.General.PeakWord

/-- Absolute-clock bounds on a finite piece. The trace y is indexed
locally. Its first entry need only dominate admissible starts up to entry. -/
structure GlobalWord (b : Nat) (a p : Int) (T len entry exit : Nat) (y : Nat → Nat) : Prop where
  initial : ∀ z ≤ entry, Chart.Normal b a ⟨T, ↑z⟩ p → z ≤ y 0
  restart : ∀ t ≤ len, ∀ z ≤ floor b a, Chart.Normal b a ⟨T+t, ↑z⟩ p → z ≤ y t
  step : ∀ t < len, ∀ z ≤ y t, Chart.Normal b a ⟨T+t, ↑z⟩ p →
    Chart.positive b a (T+t) z ≤ ↑(y (t+1))
  small : ∀ t < len, y t < b^5-(b-1)
  last : y len ≤ exit

def Chunk (b : Nat) (a p : Int) (T len entry exit : Nat) : Prop :=
  ∃ y : Nat → Nat, GlobalWord b a p T len entry exit y

variable {b T t m n len limit entry middle exit z : Nat} {a c p q : Int}
  {y : Nat → Nat}

private theorem local_normal (hb : 2 ≤ b)
    (norm : Chart.Normal b a ⟨T+t, ↑z⟩ p) :
    Chart.Normal b (a - digits b T) ⟨t, ↑z⟩ ((2 : Int)^T*p) := by
  have h := Matched.normal_drop (x := fun _ => z) (T := T) (Y := 0) (t := T+t)
    hb (Nat.le_add_right _ _) (Nat.zero_le _) norm
  simpa only [Matched.coefficient, digits_zero, Int.ofNat_zero, Int.add_zero,
    Nat.add_sub_cancel_left, Matched.drop, Nat.sub_zero] using h

/-- Reinsert the clock prefix T in a local word. At the terminal point
only the phase is translated, so the prefix need not persist past it. -/
theorem LocalWord.chunk (word : LocalWord b a c q len limit entry exit y) (hb : 2 ≤ b)
    (align : b^m ∣ T) (fit : len ≤ b^m) (cap : limit ≤ b^5-(b-1))
    (cost : c = a - digits b T) (tag : q = (2 : Int)^T*p) :
    Chunk b a p T len entry exit := by
  subst c q
  refine ⟨y, ?_, ?_, ?_, fun t ht => Nat.lt_of_lt_of_le (word.small t ht) cap, word.last⟩
  · intro z hz phase
    exact word.initial z hz (local_normal (t := 0) hb phase)
  · intro t ht z hz phase
    exact word.restart t ht z hz (local_normal hb phase)
  · intro t ht z hz phase
    have hs := word.step t ht z hz (local_normal hb phase)
    have hd := Matched.digits_remove hb align (Nat.le_add_right T t)
      (Nat.add_lt_add_left (Nat.lt_of_lt_of_le ht fit) T)
    rw [Nat.add_sub_cancel_left] at hd
    unfold Chart.positive at hs ⊢
    rw [hd]
    omega

/- Redirect the terminal update to any bound that dominates the admissible
states below the old output bound. Negative outputs need no phase check. -/
private theorem redirect (hb : 2 ≤ b) (norm : Chart.Normal b a ⟨t, ↑z⟩ p)
    (old : Chart.positive b a t z ≤ ↑middle)
    (cap : ∀ u ≤ middle, Chart.Normal b a ⟨t+1, ↑u⟩ p → u ≤ exit) :
    Chart.positive b a t z ≤ ↑exit := by
  let value := Chart.positive b a t z
  by_cases negative : value < 0
  · change value ≤ (exit : Int)
    omega
  let x := fun i : Nat => if i = t then z else value.toNat
  have current : x t = z := if_pos rfl
  have next : x (t+1) = value.toNat := if_neg (by omega)
  have eq : (value.toNat : Int) = value := Int.toNat_of_nonneg (by omega)
  have move : ExactPortion b a t (t+1) x := by
    intro i hi hi'
    rw [show i = t by omega, current, next]
    exact eq
  have initial : Chart.Normal b a ⟨t, ↑(x t)⟩ p := by rwa [current]
  have out := move.phase hb initial (t+1) (Nat.le_succ _) (Nat.le_refl _)
  rw [next] at out
  change value ≤ (middle : Int) at old
  have h := cap value.toNat (by omega) out
  change value ≤ (exit : Int)
  omega

/-- Concatenate adjacent pieces. The value at their shared endpoint is
the initial bound from the second piece, even if that bound is clipped. -/
theorem Chunk.join (left : Chunk b a p T m entry middle)
    (right : Chunk b a p (T+m) n middle exit) (hb : 2 ≤ b) :
    Chunk b a p T (m+n) entry exit := by
  obtain ⟨u, x⟩ := left
  obtain ⟨v, y⟩ := right
  let w := fun t : Nat => if t < m then u t else v (t-m)
  have before (t : Nat) (ht : t < m) : w t = u t := if_pos ht
  have after (t : Nat) (ht : m ≤ t) : w t = v (t-m) := if_neg (by omega)
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz phase
    by_cases pos : 0 < m
    · rw [before _ pos]
      exact x.initial _ hz phase
    have hm : m = 0 := by omega
    have bound := x.last
    have first := x.initial _ hz phase
    rw [hm] at bound
    rw [after 0 (by omega), Nat.zero_sub]
    apply y.initial _ (Nat.le_trans first bound)
    rwa [hm, Nat.add_zero]
  · intro t ht z hz phase
    by_cases h : t < m
    · rw [before _ h]
      exact x.restart _ (Nat.le_of_lt h) _ hz phase
    rw [after _ (by omega)]
    apply y.restart _ (by omega) _ hz
    rwa [show T+m+(t-m) = T+t by omega]
  · intro t ht z hz phase
    by_cases h : t < m
    · rw [before _ h] at hz
      have step := x.step _ h _ hz phase
      by_cases next : t+1 < m
      · rw [before _ next]
        exact step
      have endpt : t+1 = m := by omega
      rw [endpt] at step
      rw [endpt, after _ (Nat.le_refl _), Nat.sub_self]
      have cap := x.last
      apply redirect hb phase (by omega : Chart.positive b a (T+t) z ≤ ↑middle)
      intro i hi norm
      apply y.initial _ hi
      rwa [show T+m = T+t+1 by omega]
    rw [after _ (by omega)] at hz
    rw [after _ (by omega), show t+1-m = t-m+1 by omega]
    have norm : Chart.Normal b a ⟨T+m+(t-m), ↑z⟩ p := by
      rwa [show T+m+(t-m) = T+t by omega]
    have step := y.step (t-m) (by omega) _ hz norm
    rwa [show T+m+(t-m) = T+t by omega] at step
  · intro t ht
    by_cases h : t < m
    · rw [before _ h]
      exact x.small _ h
    rw [after _ (by omega)]
    exact y.small _ (by omega)
  · rw [after _ (by omega), Nat.add_sub_cancel_left]
    exact y.last


/-- The largest admissible height at or below V. Use a phase supplied by
the small rotation table, so the evaluator need not compute 2^T. -/
def resumeHeight (b V T : Nat) (a phase : Int) :=
  V - (((V : Int) - T + a - 1 - phase) % ↑(b-1)).toNat

theorem resume_dominates {V : Nat} {phase : Int}
    (tag : phase % ↑(b-1) = ((2 : Int)^T*p) % ↑(b-1))
    (le : z ≤ V) (norm : Chart.Normal b a ⟨T, ↑z⟩ p) :
    z ≤ resumeHeight b V T a phase := by
  have same : ((V : Int) - T + a - 1 - phase) % ↑(b-1) =
      ((V : Int) - z) % ↑(b-1) := by
    simp only [Chart.Normal, Chart.phase] at norm
    rw [Int.sub_emod, tag, ← norm, ← Int.sub_emod]
    congr 1
    omega
  rw [resumeHeight, same, ← Int.ofNat_sub le, ← Int.ofNat_emod, Int.toNat_ofNat]
  have := Nat.mod_le (V-z) (b-1)
  omega

theorem resume_spec {V : Nat} {phase : Int} (hb : 2 ≤ b) (hv : b-1 ≤ V)
    (tag : phase % ↑(b-1) = ((2 : Int)^T*p) % ↑(b-1)) :
    let u := resumeHeight b V T a phase
    u ≤ V ∧ V < u + (b-1) ∧ Chart.Normal b a ⟨T, ↑u⟩ p := by
  let v := (V : Int) - T + a - 1 - phase
  have hp : 0 < (↑(b-1) : Int) := by omega
  have lo := Int.emod_nonneg v (by omega : (↑(b-1) : Int) ≠ 0)
  have hi := Int.emod_lt_of_pos v hp
  have h : (↑(resumeHeight b V T a phase) : Int) = ↑V - v % ↑(b-1) := by
    change (↑(V - (v % ↑(b-1)).toNat) : Int) = _
    omega
  refine ⟨Nat.sub_le _ _, by omega, ?_⟩
  change Chart.phase a ⟨T, ↑(resumeHeight b V T a phase)⟩ % ↑(b-1) = ((2 : Int)^T*p) % ↑(b-1)
  rw [← tag, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  rw [show Chart.phase a ⟨T, ↑(resumeHeight b V T a phase)⟩ - phase =
    v - v % ↑(b-1) by simp only [Chart.phase]; unfold v at *; omega]
  exact Int.dvd_sub_of_emod_eq rfl

/-- An output cap may be reduced to any number dominating the admissible
outputs below that cap. This also handles a restart at the joining time. -/
theorem Chunk.reclip (word : Chunk b a p T len entry middle) (hb : 2 ≤ b)
    (cap : ∀ z ≤ middle, Chart.Normal b a ⟨T+len, ↑z⟩ p → z ≤ exit) :
    Chunk b a p T len entry exit := by
  have tail : Chunk b a p (T+len) 0 middle exit := by
    obtain ⟨y, h⟩ := word
    refine ⟨fun _ => exit, cap, ?_, by intro t ht; omega, by intro t ht; omega, Nat.le_refl _⟩
    intro t ht z hz norm
    rw [Nat.eq_zero_of_le_zero ht, Nat.add_zero] at norm
    exact cap z (Nat.le_trans (h.restart _ (Nat.le_refl _) _ hz norm) h.last) norm
  exact word.join tail hb

theorem Chunk.reset (word : Chunk b a p T len entry exit) (hb : 2 ≤ b) {phase : Int}
    (tag : phase % ↑(b-1) = ((2 : Int)^(T+len)*p) % ↑(b-1)) :
    Chunk b a p T len entry (resumeHeight b exit (T+len) a phase) :=
  word.reclip hb (fun _ le norm => resume_dominates tag le norm)

theorem Chunk.entry_limit (word : Chunk b a p T len middle exit)
    (init : ∀ z ≤ entry, Chart.Normal b a ⟨T, ↑z⟩ p → z ≤ middle) :
    Chunk b a p T len entry exit := by
  obtain ⟨y, h⟩ := word
  exact ⟨y, fun z le norm => h.initial _ (init z le norm) norm,
    h.restart, h.step, h.small, h.last⟩

theorem Chunk.weaken (word : Chunk b a p T len entry exit) {entry' exit' : Nat}
    (hin : entry' ≤ entry) (hout : exit ≤ exit') : Chunk b a p T len entry' exit' := by
  obtain ⟨y, h⟩ := word
  exact ⟨y, fun _ le => h.initial _ (Nat.le_trans le hin), h.restart, h.step, h.small,
    Nat.le_trans h.last hout⟩

/-- Concatenate any positive number of adjacent pieces of the same width. -/
theorem Chunk.chain (hb : 2 ≤ b) (pos : 0 < n) (state : Nat → Nat)
    (pieces : ∀ j < n, Chunk b a p (T+j*len) len (state j) (state (j+1))) :
    Chunk b a p T (n*len) (state 0) (state n) := by
  cases n with
  | zero => omega
  | succ n =>
    clear pos
    induction n with
    | zero => simpa only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] using pieces 0 (by omega)
    | succ n ih =>
      have prev := ih (fun j hj => pieces _ (by omega))
      rw [Nat.succ_mul (n+1)]
      exact prev.join (pieces (n+1) (by omega)) hb

/-- A complete collection of cells supplies the original upper word. -/
theorem upper_of_cells (hb : 2 ≤ b) (state : Nat → Nat)
    (initial : ∀ z ≤ start b a, Chart.Normal b a ⟨0, ↑z⟩ p → z ≤ state 0)
    (cells : ∀ j < b^2, Chunk b a p (j*b^2) (b^2) (state j) (state (j+1)))
    (final : state (b^2) ≤ floor b a) : ∃ y, Upper b a p y := by
  have all := Chunk.chain (T := 0) (len := b^2) (a := a) (p := p) hb
    (Nat.pow_pos (by omega) : 0 < b^2) state (fun j hj => by rw [Nat.zero_add]; exact cells j hj)
  rw [← Nat.pow_add, show 2+2 = 4 by decide] at all
  obtain ⟨y, h⟩ := all.entry_limit initial
  exact ⟨y, h.initial, by simpa only [Nat.zero_add] using h.restart,
    by simpa only [Nat.zero_add] using h.step, h.small, Nat.le_trans h.last final⟩

end Classification.General.PeakWord
