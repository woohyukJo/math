import Classification.General.Digits

/-! Signed clock and depth coordinates in a square block (EntranceChain §3).
The clock is retained on a hold. A negative depth places the point in the
next physical cell, while the signed clock still labels the previous one. -/
namespace Classification.General

structure Chart (b h P H d : Nat) (A : Int) : Prop where
  base : 3 ≤ b
  width : P = b^h
  height : H = (b-1)*h
  balance : (d : Int) + H + A = P

namespace Chart

structure State where
  clock : Nat
  depth : Int
  deriving DecidableEq, Repr

def coord (P : Nat) (s : State) : Int := ↑((s.clock+1)*P) - 1 - s.depth
def position (P : Nat) (s : State) := (coord P s).toNat
def cell (s : State) : Nat := if 0 ≤ s.depth then s.clock else s.clock+1

structure Valid (P : Nat) (s : State) : Prop where
  lower : -(P : Int) ≤ s.depth
  upper : s.depth < P
  inside : cell s < P

/-- Tentative depth on a nonnegative input. -/
def positive (b : Nat) (A : Int) (t w : Nat) : Int :=
  (w : Int) + digits b w + A - digits b t

/-- Tentative right offset on a negative input of depth `-1-y`. -/
def negative (b H : Nat) (A : Int) (t y : Nat) : Int :=
  (y : Int) + digits b y + digits b (t+1) - H - A

def raw (b H : Nat) (A : Int) (s : State) : Int :=
  if 0 ≤ s.depth then positive b A s.clock s.depth.toNat
  else -1 - negative b H A s.clock (-1-s.depth).toNat

def Holds (b P H : Nat) (A : Int) (s : State) : Prop := (P : Int) ≤ raw b H A s

instance (b P H : Nat) (A : Int) (s : State) : Decidable (Holds b P H A s) := by
  unfold Holds
  infer_instance

def advance (b P H : Nat) (A : Int) (s : State) : State :=
  if Holds b P H A s then ⟨s.clock, raw b H A s - P⟩ else ⟨s.clock+1, raw b H A s⟩

variable {b h P H d t w y : Nat} {A : Int} {s : State}

theorem position_cast (hu : s.depth < (P : Int)) :
    (position P s : Int) = coord P s := by
  apply Int.toNat_of_nonneg
  unfold coord
  rw [Nat.succ_mul]
  omega

theorem position_positive (hu : s.depth < (P : Int)) (hs : 0 ≤ s.depth) :
    position P s = (s.clock+1)*P-1-s.depth.toNat := by
  have he := position_cast hu
  unfold coord at he
  omega

theorem position_negative (hs : s.depth < 0) :
    position P s = (s.clock+1)*P + (-1-s.depth).toNat := by
  unfold position coord
  omega

theorem cell_bounds (hl : -(P : Int) ≤ s.depth) (hu : s.depth < P) :
    cell s * P ≤ position P s ∧ position P s < (cell s+1)*P := by
  have he := position_cast hu
  unfold coord at he
  rw [Nat.succ_mul] at he
  rw [Nat.succ_mul]
  unfold cell
  split
  · omega
  rw [Nat.succ_mul]
  omega

theorem Valid.in_block (hs : Valid P s) : position P s < P*P :=
  Nat.lt_of_lt_of_le (cell_bounds hs.lower hs.upper).2 (Nat.mul_le_mul_right _ hs.inside)

theorem Valid.of_position (hl : -(P : Int) ≤ s.depth) (hu : s.depth < P)
    (inside : position P s < P*P) : Valid P s :=
  ⟨hl, hu, Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (cell_bounds hl hu).1 inside)⟩

theorem Valid.clock_lt (hs : Valid P s) : s.clock < P := by
  have := hs.inside
  unfold cell at this
  split at this <;> omega

theorem retain (hh : Holds b P H A s) :
    advance b P H A s = ⟨s.clock, raw b H A s - P⟩ := if_pos hh

theorem ordinary (hh : ¬ Holds b P H A s) :
    advance b P H A s = ⟨s.clock+1, raw b H A s⟩ := if_neg hh

variable (S : Chart b h P H d A)
include S

theorem digit_bound {w : Nat} (hw : w < P) : digits b w ≤ H := by
  have hb := S.base
  have := digits_complement (by omega : 2 ≤ b) h w (by rw [← S.width]; exact hw)
  rw [S.height]
  omega

/-- The identity before compensating for a possible hold. It remains
valid if the output depth is negative or crosses the end of the block. -/
theorem step_positive (t : Nat) (hw : w < P) :
    (step b d ((t+1)*P-1-w) : Int) = ↑((t+2)*P) - 1 - positive b A t w := by
  have hb := S.base
  have hb2 : 2 ≤ b := by omega
  have decomp : (t+1)*P-1-w = t*P+(P-1-w) := by rw [Nat.succ_mul]; omega
  have sep : digits b ((t+1)*P-1-w) = digits b t + digits b (P-1-w) := by
    rw [decomp, S.width, digits_prefix hb2 _ _ _ (by rw [← S.width]; omega)]
  have total : digits b (P-1-w) + digits b w = H := by
    rw [S.width, S.height]
    exact digits_complement hb2 h w (by rw [← S.width]; exact hw)
  have hd := S.balance
  rw [step, sep, positive, Nat.succ_mul (t+1), Nat.succ_mul t]
  omega

theorem step_negative (t : Nat) (hy : y < P) :
    (step b d ((t+1)*P+y) : Int) = ↑((t+2)*P) + negative b H A t y := by
  have hb := S.base
  have sep : digits b ((t+1)*P+y) = digits b (t+1) + digits b y := by
    rw [S.width, digits_prefix (by omega : 2 ≤ b) _ _ _ (by rw [← S.width]; exact hy)]
  have hd := S.balance
  rw [step, sep, negative, Nat.succ_mul (t+1)]
  omega

theorem step_raw (hl : -(P : Int) ≤ s.depth) (hu : s.depth < P) :
    (step b d (position P s) : Int) = ↑((s.clock+2)*P) - 1 - raw b H A s := by
  unfold raw
  split
  · rename_i hs
    rw [position_positive hu hs, S.step_positive _ (by omega)]
  · rename_i hs
    rw [position_negative (by omega : s.depth < 0), S.step_negative _ (by omega)]
    omega

theorem step_coord (hl : -(P : Int) ≤ s.depth) (hu : s.depth < P) :
    (step b d (position P s) : Int) = coord P (advance b P H A s) := by
  rw [S.step_raw hl hu]
  unfold advance
  split
  · simp only [coord]
    rw [Nat.succ_mul (s.clock+1)]
    omega
  rfl

theorem step_position (hl : -(P : Int) ≤ s.depth) (hu : s.depth < P) :
    step b d (position P s) = position P (advance b P H A s) := by
  exact congrArg Int.toNat (S.step_coord hl hu)

omit S in
/-- A negative input never causes a hold of the signed clock. If its
output becomes nonnegative, it starts again at a small depth. -/
theorem negative_upper (hs : s.depth < 0) : raw b H A s < (H : Int) + A := by
  rw [raw, if_neg (by omega), negative]
  omega

theorem no_negative_hold (hs : s.depth < 0) : ¬ Holds b P H A s := by
  have := negative_upper (b := b) (H := H) (A := A) hs
  have := S.balance
  unfold Holds
  omega

/-- A hold is a nonnegative input whose tentative depth crosses P.
The reset is strictly below P and at most H plus the absolute coefficient. -/
theorem reset (hu : s.depth < (P : Int)) (hh : Holds b P H A s) :
    0 ≤ s.depth ∧ (advance b P H A s).clock = s.clock ∧
    0 ≤ (advance b P H A s).depth ∧ (advance b P H A s).depth < P ∧
    (advance b P H A s).depth ≤ (H : Int) + A.natAbs := by
  have hs : 0 ≤ s.depth := Int.le_of_not_gt (fun h => S.no_negative_hold h hh)
  have bound := S.digit_bound (by omega : s.depth.toNat < P)
  have := S.balance
  have := Int.le_natAbs (a := A)
  rw [retain hh]
  unfold Holds at hh
  rw [raw, if_pos hs, positive] at hh ⊢
  dsimp only
  omega

theorem advance_upper (hu : s.depth < (P : Int)) : (advance b P H A s).depth < P := by
  by_cases hh : Holds b P H A s
  · exact (S.reset hu hh).2.2.2.1
  rw [ordinary hh]
  exact Int.lt_of_not_ge hh

/-- The first negative output from nonnegative depth has bounded magnitude. -/
theorem first_negative_bound (hs : Valid P s) (hpos : 0 ≤ s.depth) :
    -((H : Int)+A.natAbs) ≤ (advance b P H A s).depth := by
  by_cases hh : Holds b P H A s
  · have := (S.reset hs.upper hh).2.2.1
    omega
  have bound := S.digit_bound hs.clock_lt
  have hA := Int.le_natAbs (a := -A)
  rw [Int.natAbs_neg] at hA
  rw [ordinary hh, raw, if_pos hpos, positive]
  dsimp only
  omega

def phase (A : Int) (s : State) : Int := s.depth - ↑s.clock + A - 1

/-- The phase after factoring out the doubling caused by the clock.
No division by two in the even digit modulus is required. -/
def Normal (b : Nat) (A : Int) (s : State) (p : Int) : Prop :=
  phase A s % ↑(b-1) = ((2 : Int)^s.clock * p) % ↑(b-1)

private theorem digit_correction (x : Nat) :
    ((b-1 : Nat) : Int) ∣ (digits b x : Int) - x := by
  have hb := S.base
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.ofNat_emod, ← Int.ofNat_emod,
      digits_mod (by omega : 2 ≤ b)]

theorem width_correction : ((b-1 : Nat) : Int) ∣ (1 : Int) - P := by
  have hb := S.base
  have h2 : 2 ≤ b := by omega
  have he := S.digit_correction (1*b^h)
  rw [digits_shift h2, digits_small h2 1 h2, Nat.one_mul, ← S.width] at he
  exact he

theorem height_dvd : ((b-1 : Nat) : Int) ∣ (H : Int) := by
  rw [S.height]
  exact Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)

private theorem raw_phase (s : State) :
    ((b-1 : Nat) : Int) ∣ raw b H A s - (2*s.depth + A - ↑s.clock) := by
  by_cases hs : 0 ≤ s.depth
  · have both := Int.dvd_sub (S.digit_correction s.depth.toNat) (S.digit_correction s.clock)
    rw [show raw b H A s - (2*s.depth+A-↑s.clock) =
        ((digits b s.depth.toNat : Int)-s.depth.toNat) - ((digits b s.clock : Int)-s.clock) by
          rw [raw, if_pos hs, positive]; omega]
    exact both
  let y := (-1-s.depth).toNat
  have both := Int.dvd_sub (Int.dvd_sub S.height_dvd (S.digit_correction y))
    (S.digit_correction (s.clock+1))
  rw [show raw b H A s - (2*s.depth+A-↑s.clock) =
      (H : Int) - ((digits b y : Int)-y) - ((digits b (s.clock+1) : Int)-↑(s.clock+1)) by
        rw [raw, if_neg hs, negative]; unfold y; omega]
  exact both

/-- The phase doubles in both sign cases, including a retained clock. -/
theorem phase_advance (s : State) :
    phase A (advance b P H A s) % ↑(b-1) = (2*phase A s) % ↑(b-1) := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  have he : phase A (advance b P H A s) - 2*phase A s =
      raw b H A s - (2*s.depth + A - ↑s.clock) +
        (if Holds b P H A s then (1 : Int)-P else 0) := by
    unfold advance
    split <;> simp only [phase] <;> omega
  rw [he]
  apply Int.dvd_add (S.raw_phase s)
  split
  · exact S.width_correction
  exact Int.dvd_zero _

/-- Ordinary steps keep the label and a signed hold doubles it. -/
theorem normal_advance {p : Int} (hs : Normal b A s p) :
    Normal b A (advance b P H A s) (if Holds b P H A s then 2*p else p) := by
  unfold Normal at hs ⊢
  rw [S.phase_advance, Int.mul_emod, hs, ← Int.mul_emod]
  by_cases hh : Holds b P H A s
  · rw [if_pos hh, retain hh, Int.mul_left_comm 2]
  rw [if_neg hh, ordinary hh]
  dsimp only
  rw [Int.pow_succ, Int.mul_comm _ 2, Int.mul_assoc]

/-- The phase of the chart is the negative of the local shifted residue. -/
theorem local_phase (hu : s.depth < (P : Int)) :
    phase A s % ↑(b-1) = (-↑(position P s+d) : Int) % ↑(b-1) := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  have hprod := Int.dvd_trans S.width_correction
    (Int.dvd_mul_left (-((s.clock : Int)+2)) (1-(P : Int)))
  have hd := S.balance
  have he : phase A s - -↑(position P s+d) =
      (-((s.clock : Int)+2)) * (1-(P : Int)) - H := by
    rw [Int.ofNat_add, position_cast hu, coord, Nat.succ_mul, Int.ofNat_add,
        Int.ofNat_mul, phase, Int.neg_mul, Int.mul_sub, Int.mul_one, Int.add_mul]
    omega
  rw [he]
  exact Int.dvd_sub hprod S.height_dvd

/-- From clock P in one block to clock zero in its successor, the
coefficient decreases by one and the label advances by P doublings. -/
theorem normal_cross {p : Int} (hs : Normal b A s p) (ht : s.clock = P) :
    Normal b (A-1) ⟨0, s.depth⟩ ((2 : Int)^P*p) := by
  unfold Normal at hs ⊢
  rw [ht] at hs
  dsimp only
  rw [Int.pow_zero, Int.one_mul, ← hs, Eq.comm, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  rw [show phase A s - phase (A-1) ⟨0, s.depth⟩ = 1-(P : Int) by
        simp only [phase, ht, Int.ofNat_zero]; omega]
  exact S.width_correction

omit S in
theorem position_cross (hu : s.depth < (P : Int)) (ht : s.clock = P) :
    position P s = P*P + position P ⟨0, s.depth⟩ := by
  have he := position_cast hu
  have he' := position_cast (s := ⟨0, s.depth⟩) (P := P) hu
  simp only [coord, ht, Nat.zero_add, Nat.one_mul, Nat.succ_mul] at he he'
  omega

def enter (P x : Nat) : State := ⟨0, (P : Int)-1-x⟩

omit S in
theorem position_enter (P x : Nat) : position P (enter P x) = x := by
  simp only [position, coord, enter, Nat.zero_add, Nat.one_mul]
  omega

omit S in
theorem valid_enter {x : Nat} (hx : x < P+P) (inside : x < P*P) :
    Valid P (enter P x) := by
  apply Valid.of_position
  · simp only [enter]; omega
  · simp only [enter]; omega
  rwa [position_enter]

/-- The last signed clock is either P or one less. In the latter case
the incoming offset equals the magnitude of the negative depth minus one. -/
theorem exit_clock {x : Nat} (hs : Valid P s)
    (hl : -(P : Int) ≤ (advance b P H A s).depth)
    (exit : position P (advance b P H A s) = P*P+x) :
    ((advance b P H A s).clock = P ∧
        (advance b P H A s).depth = (enter P x).depth) ∨
    ((advance b P H A s).clock+1 = P ∧
        (advance b P H A s).depth = -1-(x : Int)) := by
  let z := advance b P H A s
  have hclock : z.clock ≤ P := by
    have := hs.clock_lt
    unfold z advance
    split <;> dsimp only <;> omega
  have eq : (↑(P*P+x) : Int) = ↑((z.clock+1)*P)-1-z.depth := by
    rw [← exit]
    exact position_cast (S.advance_upper hs.upper)
  change -(P : Int) ≤ z.depth at hl
  have near : P ≤ z.clock+1 := by
    by_cases h : P ≤ z.clock+1
    · exact h
    have le := Nat.mul_le_mul_right P (by omega : z.clock+2 ≤ P)
    rw [Nat.succ_mul (z.clock+1)] at le
    omega
  by_cases h : z.clock = P
  · rw [h, Nat.succ_mul] at eq
    refine .inl ⟨h, ?_⟩
    change z.depth = (P : Int)-1-x
    omega
  have he : z.clock+1 = P := by omega
  rw [he] at eq
  exact .inr ⟨he, by change z.depth = _; omega⟩

/-- Reset the clock on entering the next block. The power accounts for
the actual exit clock, including the early crossing at a negative depth. -/
theorem normal_arrival {x : Nat} {p : Int} (hs : Normal b A s p)
    (hu : s.depth < (P : Int)) (exit : position P s = P*P+x) :
    Normal b (A-1) (enter P x) ((2 : Int)^s.clock*p) := by
  have he := position_cast hu
  rw [exit, coord, Nat.succ_mul, Int.ofNat_add, Int.ofNat_add, Int.ofNat_mul,
      Int.ofNat_mul] at he
  have correction : phase A s - phase (A-1) (enter P x) =
      ((P : Int)+1-s.clock)*(1-P) := by
    simp only [phase, enter, Int.ofNat_zero, Int.mul_sub, Int.mul_one, Int.sub_mul,
      Int.add_mul, Int.one_mul]
    omega
  unfold Normal at hs ⊢
  rw [show (enter P x).clock = 0 from rfl, Int.pow_zero, Int.one_mul]
  rw [← hs, Eq.comm, Int.emod_eq_emod_iff_emod_sub_eq_zero, correction]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_trans S.width_correction (Int.dvd_mul_left _ _))

def run (b P H : Nat) (A : Int) (s : State) : Nat → State
  | 0 => s
  | n+1 => advance b P H A (run b P H A s n)

def holdCount (b P H : Nat) (A : Int) (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => holdCount b P H A s n + if Holds b P H A (run b P H A s n) then 1 else 0

omit S in
theorem run_clock (b P H : Nat) (A : Int) (s : State) (n : Nat) :
    (run b P H A s n).clock + holdCount b P H A s n = s.clock+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, holdCount, advance]
    split <;> dsimp only <;> omega

theorem run_upper (hu : s.depth < (P : Int)) (n : Nat) :
    (run b P H A s n).depth < P := by
  induction n with
  | zero => exact hu
  | succ n ih => exact S.advance_upper ih

theorem run_normal {p : Int} (hs : Normal b A s p) (n : Nat) :
    Normal b A (run b P H A s n) ((2 : Int)^holdCount b P H A s n * p) := by
  induction n with
  | zero => simpa only [run, holdCount, Int.pow_zero, Int.one_mul]
  | succ n ih =>
    have hn := S.normal_advance ih
    rw [run, holdCount]
    split
    · rename_i hh
      rw [if_pos hh] at hn
      rw [Int.pow_succ, Int.mul_comm _ 2, Int.mul_assoc]
      exact hn
    · rename_i hh
      rw [if_neg hh] at hn
      exact hn

/-- Along a segment with no signed hold every physical step adds one
to the clock and the normalized label stays fixed. -/
theorem ordinary_segment {i n : Nat} {p : Int} (hi : i ≤ n)
    (hn : Normal b A (run b P H A s i) p)
    (absent : ∀ j, i ≤ j → j < n → ¬ Holds b P H A (run b P H A s j)) :
    (run b P H A s n).clock = (run b P H A s i).clock + (n-i) ∧
    Normal b A (run b P H A s n) p := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hi
  clear hi
  induction k with
  | zero => exact ⟨by simp, hn⟩
  | succ k ih =>
    obtain ⟨he, norm⟩ := ih (fun j lo high => absent j lo (by omega))
    have h := absent (i+k) (by omega) (by omega)
    have next := S.normal_advance norm
    rw [if_neg h] at next
    rw [Nat.add_succ, run]
    refine ⟨?_, next⟩
    rw [ordinary h]
    dsimp only
    omega

end Chart
end Classification.General
