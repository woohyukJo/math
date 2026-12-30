import Classification.General.PeakSkipChain
import Classification.General.PeakCheck

/-!
Skipping at a reference coefficient in the four-digit upper check.
A successful weak cell returns to V, so its successor may be skipped
again. The last cell can use an independent strong return to H.
-/

namespace Classification.General.PeakWord

variable {b j T n entry exit : Nat} {a ref p c : Int}

/-- The two-digit clock prefix of cell j contributes its digit sum. -/
def cellCost (b : Nat) (a : Int) (j : Nat) := a - ↑(j/b + j%b)

theorem cellCost_eq (hb : 2 ≤ b) (hj : j < b^2) (a : Int) :
    cellCost b a j = a - digits b (j*b^2) := by
  have hi := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
    (by rwa [← Nat.pow_two] : j < b*b)
  rw [cellCost, digits_shift hb, digits_eq hb j, digits_small hb _ hi]

theorem cellCost_last (hb : 2 ≤ b) (hj : j+1 = b^2) (a : Int) :
    cellCost b a j = a - ↑(2*(b-1) : Nat) := by
  have h := digits_complement hb 2 0 (by omega)
  rw [digits_zero, Nat.sub_zero, Nat.add_zero, show b^2-1 = j by omega, Nat.mul_comm] at h
  rw [cellCost_eq hb (by omega), digits_shift hb, h]

theorem ShortChecked.strong_cell (check : ShortChecked b a c) (hb : 11 ≤ b)
    (align : b^2 ∣ T) (cost : c = a - digits b T) (p : Int) :
    Chunk b a p T (b^2) (start b a) (floor b a) := by
  obtain ⟨y, word⟩ := check ((2 : Int)^T*p)
  have := skip_room hb
  exact word.chunk (by omega) align (Nat.le_refl _) (by omega) cost rfl

theorem ShortChecked.skip (check : ShortChecked b a ref) (hb : 11 ≤ b) (ha : a ≤ 1)
    (href : ref ≤ a) (align : b^2 ∣ T) (cheap : a - digits b T ≤ ref) (p : Int) :
    Chunk b a p T (b^2) (start b a) (start b a) := by
  obtain ⟨y, word⟩ := check.lower hb ha href cheap ((2 : Int)^T*p)
  exact word.chunk (by omega) align (Nat.le_refl _) (skip_room hb) rfl rfl

/-- Skip any consecutive run of cheap cells. The absolute-clock phase
at the end can be used with Chunk.reset before resuming evaluation. -/
theorem ShortChecked.skip_run (check : ShortChecked b a ref) (hb : 11 ≤ b) (ha : a ≤ 1)
    (href : ref ≤ a) (align : b^2 ∣ T) (positive : 0 < n)
    (cheap : ∀ i < n, a - digits b (T+i*b^2) ≤ ref) (p : Int) :
    Chunk b a p T (n*b^2) (start b a) (start b a) := by
  apply Chunk.chain (by omega : 2 ≤ b) positive (fun _ => start b a)
  intro i hi
  exact check.skip hb ha href (Nat.dvd_add align (Nat.dvd_mul_left _ i)) (cheap i hi) p

/-- Reference tests do not depend on the phase of the long word. -/
structure SkipChecks (b : Nat) (a ref : Int) : Prop where
  base : 11 ≤ b
  high : a ≤ 1
  below : ref ≤ a
  weak : ShortChecked b a ref
  last : ShortChecked b a (a - ↑(2*(b-1) : Nat))

theorem SkipChecks.of_tests (hb : 11 ≤ b) (ha : a ≤ 1) (href : ref ≤ a)
    (weak : shortTest b a ref = true) (last : shortTest b a (a - ↑(2*(b-1) : Nat)) = true) :
    SkipChecks b a ref :=
  ⟨hb, ha, href, shortTest_sound hb ha weak, shortTest_sound hb ha last⟩

theorem SkipChecks.terminal (checks : SkipChecks b a ref) (hj : j+1 = b^2) (p : Int) :
    Chunk b a p (j*b^2) (b^2) (start b a) (floor b a) := by
  have hb : 2 ≤ b := Nat.le_trans (by decide) checks.base
  exact checks.last.strong_cell checks.base (Nat.dvd_mul_left _ j)
    ((cellCost_last hb hj a).symm.trans (cellCost_eq hb (by omega) a)) p

/-- The caller can use a periodic table instead of exponentiating at
each boundary. Congruence suffices for the exact upper-word conditions. -/
def CellPhases (b : Nat) (p : Int) (phase : Nat → Int) : Prop :=
  ∀ j ≤ b^2, phase j % ↑(b-1) = ((2 : Int)^(j*b^2)*p) % ↑(b-1)

/-- An explicit cell is evaluated with its actual entering cap and the
outer restart allowance. Only its two low clock digits are traversed. -/
def directCell (b : Nat) (a : Int) (phase : Nat → Int) (j entry : Nat) :=
  evaluateAt b (floor b a) (max (floor b a) entry) (cellCost b a j) (phase j)
    (b^4) (fast4 b) (b^2)

def skipStep (b : Nat) (a ref : Int) (phase : Nat → Int) (j entry : Nat) :=
  if entry ≤ start b a ∧ j+1 = b^2 then floor b a
  else if entry ≤ start b a ∧ cellCost b a j ≤ ref then
    resumeHeight b (start b a) ((j+1)*b^2) a (phase (j+1))
  else directCell b a phase j entry

def skipResult (b : Nat) (a ref : Int) (phase : Nat → Int) : Nat :=
  walk (b^4) (skipStep b a ref phase) (b^2) 0 (start b a)

variable {phase : Nat → Int}

theorem directCell_sound (hb : 11 ≤ b) (tags : CellPhases b p phase)
    (hj : j < b^2) (bound : directCell b a phase j entry < b^4) :
    Chunk b a p (j*b^2) (b^2) entry (directCell b a phase j entry) := by
  have hb2 : 2 ≤ b := by omega
  have len := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 4)
  obtain ⟨y, word⟩ := evaluate4_sound (a := a) (entry := max (floor b a) entry)
    (c := cellCost b a j) (p := phase j) hb (Nat.le_max_left _ _) bound len (Nat.le_refl _)
  have h := (word.congr (tags j (Nat.le_of_lt hj)).symm).chunk hb2
    (Nat.dvd_mul_left (b^2) j) (Nat.le_refl _) (by have := skip_room hb; omega)
    (cellCost_eq hb2 hj a) (p := p) rfl
  exact h.weaken (Nat.le_max_right _ _) (Nat.le_refl _)

theorem SkipChecks.step (checks : SkipChecks b a ref) (tags : CellPhases b p phase)
    (hj : j < b^2) (bound : skipStep b a ref phase j entry < b^4) :
    Chunk b a p (j*b^2) (b^2) entry (skipStep b a ref phase j entry) := by
  have hb : 2 ≤ b := Nat.le_trans (by decide) checks.base
  unfold skipStep at bound ⊢
  split
  · next last => exact (checks.terminal last.2 p).weaken last.1 (Nat.le_refl _)
  · next other =>
    split
    · next cheap =>
      have cost := cheap.2
      rw [cellCost_eq hb hj] at cost
      have weak := checks.weak.skip checks.base checks.high checks.below
        (Nat.dvd_mul_left _ j) cost p
      have tag := tags (j+1) hj
      rw [Nat.succ_mul] at tag ⊢
      exact (weak.reset hb tag).weaken cheap.1 (Nat.le_refl _)
    · next ordinary =>
      rw [if_neg other, if_neg ordinary] at bound
      exact directCell_sound checks.base tags hj bound

/-- Correctness of a whole four-digit run with individual cells omitted.
Sentinels in explicit cells cannot lead to a successful final comparison. -/
theorem SkipChecks.sound (checks : SkipChecks b a ref) (tags : CellPhases b p phase)
    (ok : skipResult b a ref phase ≤ floor b a) : ∃ y, Upper b a p y := by
  have hb := checks.base
  have span := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 4)
  have upper : floor b a < b^4 := Nat.lt_of_le_of_lt (Nat.le_add_right _ (gap b a))
    (Nat.lt_of_lt_of_le (start_lt hb checks.high) span)
  let state : Nat → Nat := Nat.rec (start b a) (skipStep b a ref phase)
  have next (j : Nat) : state (j+1) = skipStep b a ref phase j (state j) := rfl
  obtain ⟨last, safe⟩ := walk_sound (len := b^2) (t := 0) upper next ok
  rw [Nat.zero_add] at last safe
  apply upper_of_cells (by omega : 2 ≤ b) state (fun _ le _ => le) _ last
  intro j hj
  have exit : state (j+1) < b^4 := by
    by_cases terminal : j+1 = b^2
    · rw [terminal]
      exact Nat.lt_of_le_of_lt last upper
    exact safe (j+1) (Nat.zero_le _) (by omega)
  rw [next] at exit ⊢
  exact checks.step tags hj exit

end Classification.General.PeakWord
