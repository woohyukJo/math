import Classification.General.PeakMachine
import Classification.General.ProgressionMax
import Classification.General.PeakSkip

/-! Direct evaluation of a full upper word or a shorter cell.
All clock sums use the four-digit formula. Position sums use the
four-digit progression correction, or at most three five-digit sums
when the input has an additional leading digit. -/
namespace Classification.General.PeakWord

def fast4 (b x : Nat) : Nat :=
  x + sum4 b x + (if x < b*b*b then 0 else if x%(b*b*b) < b-1 then b-1 else 0)

def sum5 (b x : Nat) := sum4 b (x/b) + x%b

def fast5 (b x : Nat) : Nat :=
  if x < b^4 then fast4 b x else
    let u := x-(b-1)
    let v := x-2*(b-1)
    max (max (x+sum5 b x) (u+sum5 b u)) (v+sum5 b v)

variable {b x limit len entry exit : Nat} {a c p : Int}

theorem fast4_eq (hb : 2 ≤ b) (hx : x < b^4) : fast4 b x = progressionMax b x := by
  rw [fast4, sum4_eq hb hx, progressionMax, show b^3 = b*b*b by rw [Nat.pow_succ, Nat.pow_two]]
  by_cases small : x < b*b*b
  · rw [if_pos small, if_neg (by omega)]
  simp only [if_neg small, show b*b*b ≤ x by omega, true_and]

theorem sum5_eq (hb : 2 ≤ b) (hx : x < b^5) : sum5 b x = digits b x := by
  have low : x/b < b^4 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
    rwa [← Nat.pow_succ]
  rw [sum5, sum4_eq hb low, digits_eq hb x]

theorem fast5_eq (hb : 11 ≤ b) (hx : x < b^5) : fast5 b x = progressionMax5 b x := by
  have hb2 : 2 ≤ b := by omega
  unfold fast5
  split
  · rename_i small
    rw [fast4_eq hb2 small, progression_agree hb small]
  unfold progressionMax5
  dsimp only
  rw [sum5_eq hb2 hx, sum5_eq hb2 (by omega), sum5_eq hb2 (by omega)]

theorem fast4_envelope (hb : 11 ≤ b) : Envelope b (b^4) (fast4 b) := by
  constructor
  · intro z x hx hz hm
    rw [fast4_eq (by omega) hx]
    exact progression_le hb hx hz hm
  intro x hx
  rw [fast4_eq (by omega) hx]
  exact progression_attained hb hx

theorem fast5_envelope (hb : 11 ≤ b) (hl : limit ≤ b^5) : Envelope b limit (fast5 b) := by
  constructor
  · intro z x hx hz hm
    rw [fast5_eq hb (Nat.lt_of_lt_of_le hx hl)]
    exact progression_le5 hb (Nat.lt_of_lt_of_le hx hl) hz hm
  intro x hx
  rw [fast5_eq hb (Nat.lt_of_lt_of_le hx hl)]
  exact progression_attained5 b x

/-- Output of the two-digit run at coefficient c with the fixed floor
and starting allowance prescribed by a. A failed input returns b^4. -/
def shortResult (b : Nat) (a c p : Int) :=
  evaluateAt b (floor b a) (start b a) c p (b^4) (fast4 b) (b^2)

def shortTest (b : Nat) (a c : Int) : Bool :=
  decide (∀ i < b-1, shortResult b a c i ≤ floor b a)

/-- A local part of any four-digit word, with independent starting
and terminal caps. -/
theorem evaluate4_sound (hb : 11 ≤ b) (he : floor b a ≤ entry)
    (ht : exit < b^4) (hl : len ≤ b^4)
    (ok : evaluateAt b (floor b a) entry c p (b^4) (fast4 b) len ≤ exit) :
    ∃ y, LocalWord b a c p len (b^4) entry exit y := by
  obtain ⟨y, first, rest, step, small, last⟩ := evaluateAt_sound (by omega : 2 ≤ b)
    (by unfold floor; omega : b-1 ≤ floor b a) he ht hl (fast4_envelope hb) ok
  exact ⟨y, first, rest, step, small, last⟩

theorem short_sound (hb : 11 ≤ b) (ha : a ≤ 1)
    (ok : shortResult b a c p ≤ floor b a) : ∃ y, Short b a c p y := by
  have le : floor b a ≤ start b a := Nat.le_add_right _ _
  have span := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 4)
  have top := Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le (start_lt hb ha) span)
  exact evaluate4_sound hb le top span ok

theorem shortTest_sound (hb : 11 ≤ b) (ha : a ≤ 1) (ok : shortTest b a c = true) :
    ShortChecked b a c := by
  apply ShortChecked.of_representatives (by omega)
  intro i hi
  exact short_sound hb ha (of_decide_eq_true ok i hi)

/-- The terminal height after all b^4 steps. A failed input returns
the sentinel b^5-(b-1), which is strictly above the restart floor. -/
def result (b : Nat) (a p : Int) :=
  evaluateAt b (floor b a) (start b a) a p (b^5-(b-1)) (fast5 b) (b^4)

def check (b : Nat) (a p : Int) : Bool := decide (result b a p ≤ floor b a)

theorem check_sound (hb : 11 ≤ b) (ha : a ≤ 1) (ok : check b a p = true) :
    ∃ y : Nat → Nat, Upper b a p y := by
  have hle : floor b a ≤ start b a := Nat.le_add_right _ _
  have power := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 3 ≤ 5)
  have big := Nat.mul_le_mul_left (b^2) hb
  rw [← Nat.pow_succ, show Nat.succ 2 = 3 by decide] at big
  have size := start_lt hb ha
  have square := Nat.mul_le_mul_right b hb
  rw [← Nat.pow_two] at square
  have sentinel : floor b a < b^5-(b-1) := by omega
  obtain ⟨y, first, rest, step, small, last⟩ :=
    evaluateAt_sound (by omega : 2 ≤ b) (by unfold floor; omega : b-1 ≤ floor b a)
      hle sentinel (Nat.le_refl (b^4)) (fast5_envelope hb (Nat.sub_le _ _))
      (of_decide_eq_true ok : result b a p ≤ floor b a)
  exact ⟨y, first, rest, step, small, last⟩

end Classification.General.PeakWord
