import Classification.General.ShiftedPortion
import Classification.General.LevelCrossing

/-! The four-digit upper word of ShortCarry §1. The certificate is
expressed by the inequalities on its clipped inputs. The progression
maximum is encoded by quantifying over all admissible smaller inputs. -/
namespace Classification.General.PeakWord

def floor (b : Nat) (a : Int) := 6*(b-1)+a.toNat

def gap (b : Nat) (a : Int) := if 0 < a then 2*(b-1) else b-1

def start (b : Nat) (a : Int) := floor b a + gap b a

/-- An upper witness for one initial phase. At the terminal clock the
bound may be set equal to the restart floor, even when the last actual
output is negative. -/
structure Upper (b : Nat) (a p : Int) (y : Nat → Nat) : Prop where
  initial : ∀ z ≤ start b a, Chart.Normal b a ⟨0, ↑z⟩ p → z ≤ y 0
  restart : ∀ t ≤ b^4, ∀ z ≤ floor b a, Chart.Normal b a ⟨t, ↑z⟩ p → z ≤ y t
  step : ∀ t < b^4, ∀ z ≤ y t, Chart.Normal b a ⟨t, ↑z⟩ p →
    Chart.positive b a t z ≤ ↑(y (t+1))
  small : ∀ t < b^4, y t < b^5-(b-1)
  last : y (b^4) ≤ floor b a

def Checked (b : Nat) (a : Int) (allow : Int → Prop) : Prop :=
  ∀ p, allow p → ∃ y, Upper b a p y

variable {b lo hi t u : Nat} {a c p : Int} {x y : Nat → Nat}

theorem start_lt (hb : 11 ≤ b) (ha : a ≤ 1) : start b a < b^2 := by
  have := Nat.mul_le_mul_right b hb
  rw [start, floor, gap, Nat.pow_two]
  split <;> omega

theorem start_room (hb : 11 ≤ b) (ha : a ≤ 1) : start b a < b^5+2*(b-1) := by
  have := start_lt hb ha
  have := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 5)
  omega

theorem upper_room (hb : 11 ≤ b) : b^5+2*(b-1) < b^6 := by
  have h := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 5)
  rw [Nat.pow_one] at h
  have := Nat.mul_le_mul_left (b^5) hb
  rw [Nat.pow_succ b 5]
  omega

theorem floor_lt (hb : 11 ≤ b) (ha : a ≤ 1) : floor b a < b^6 := by
  have := start_room hb ha
  have := upper_room hb
  unfold start at *
  omega

theorem digit_translate (hb : 2 ≤ b) (x n : Nat) :
    digits b (x+n) ≤ digits b x+n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := Reverse.digits_add_power hb 0 (x+n)
    rw [Nat.pow_zero, Nat.add_comm 1, Nat.add_assoc] at h
    omega

/- For a large coefficient decrease the start interval itself is
invariant. In the uppermost row use the tighter digit bound forced
by the last admissible units digit. -/
theorem invariant_step (hb : 11 ≤ b) (ha : a ≤ 1)
    (low : c + gap b a ≤ a) (h : u ≤ start b a) (t : Nat) :
    Chart.positive b c t u ≤ ↑(start b a) := by
  have split := Nat.div_add_mod u b
  have rem := Nat.mod_lt u (by omega : 0 < b)
  have hV := start_lt hb ha
  rw [Nat.pow_two] at hV
  have hq : u/b < b := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by omega)
  rw [Chart.positive, digits_eq (by omega : 2 ≤ b) u, digits_small (by omega : 2 ≤ b) _ hq]
  by_cases pos : 0 < a
  · simp only [start, floor, gap, if_pos pos] at h low ⊢
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by omega : u < 8*b)
    omega
  simp only [start, floor, gap, if_neg pos] at h low ⊢
  have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by omega : u < 7*b)
  by_cases top : u/b = 6
  · rw [top, Nat.mul_comm b 6] at split
    omega
  have product := Nat.mul_le_mul_left b (by omega : u/b ≤ 5)
  rw [Nat.mul_comm b 5] at product
  omega

theorem shift_phase {η : Nat} (eq : c+η = a) (hu : η ≤ u)
    (norm : Chart.Normal b c ⟨t, ↑u⟩ p) :
    Chart.Normal b a ⟨t, ↑(u-η)⟩ p := by
  have he : Chart.phase a ⟨t, ↑(u-η)⟩ = Chart.phase c ⟨t, ↑u⟩ := by
    simp only [Chart.phase]
    omega
  unfold Chart.Normal at norm ⊢
  rw [he]
  exact norm

/-- The coefficient can be lowered by translating the height. The
comparison is applied only at nonnegative translated inputs. -/
theorem Upper.translated (word : Upper b a p y) (hb : 2 ≤ b) (ha : a ≤ 1)
    {η : Nat} (eq : c+η = a) (hl : lo ≤ hi) (ht : hi ≤ b^4)
    (seg : ExactPortion b c lo hi x) (phase : PortionPhase b c lo hi x p)
    (init : x lo ≤ floor b a ∨ (lo = 0 ∧ x lo ≤ start b a)) :
    x hi ≤ y hi + η := by
  have first : x lo ≤ y lo + η := by
    by_cases below : x lo < η
    · omega
    have normal := shift_phase eq (Nat.le_of_not_lt below) (phase lo (Nat.le_refl _) hl)
    rcases init with h | ⟨rfl, h⟩
    · have := word.restart lo (by omega) _ (by omega : x lo-η ≤ floor b a) normal
      omega
    have := word.initial _ (by omega : x 0-η ≤ start b a) normal
    omega
  have walk (t : Nat) (hlo : lo ≤ t) (hhi : t ≤ hi) : x t ≤ y t + η := by
    induction t with
    | zero => rwa [show lo = 0 by omega] at first
    | succ t ih =>
      by_cases begin : lo = t+1
      · rwa [begin] at first
      have left : lo ≤ t := by omega
      have prev := ih left (by omega)
      have move := seg t left hhi
      rw [Chart.positive] at move
      by_cases below : x t < η
      · have hd := digit_translate hb 0 (x t)
        rw [Nat.zero_add, digits_zero] at hd
        omega
      have normal := shift_phase eq (Nat.le_of_not_lt below) (phase t left (by omega))
      have upper := word.step t (by omega) _ (by omega : x t-η ≤ y t) normal
      have hd := digit_translate hb (x t-η) η
      rw [Nat.sub_add_cancel (Nat.le_of_not_lt below)] at hd
      rw [Chart.positive] at upper
      omega
  exact walk hi hl (Nat.le_refl _)

/-- Any subinterval of the four-digit word is safe at all lower
coefficients. Completing the word returns the state to the start bound. -/
theorem Upper.lower (word : Upper b a p y) (hb : 11 ≤ b) (ha : a ≤ 1)
    (hc : c ≤ a) (hl : lo ≤ hi) (ht : hi ≤ b^4) (seg : ExactPortion b c lo hi x)
    (phase : PortionPhase b c lo hi x p)
    (init : x lo ≤ floor b a ∨ (lo = 0 ∧ x lo ≤ start b a)) :
    x hi < b^5+2*(b-1) ∧ (hi = b^4 → x hi ≤ start b a) := by
  have room := start_room hb ha
  by_cases cheap : c + gap b a ≤ a
  · have first : x lo ≤ start b a := by unfold start at *; omega
    have walk (t : Nat) (htl : lo ≤ t) (hth : t ≤ hi) : x t ≤ start b a := by
      induction t with
      | zero => rwa [show lo = 0 by omega] at first
      | succ t ih =>
        by_cases begin : lo = t+1
        · rwa [begin] at first
        have prev := ih (by omega) (by omega)
        have move := seg t (by omega) hth
        have := invariant_step hb ha cheap prev t
        omega
    have := walk hi hl (Nat.le_refl _)
    exact ⟨by omega, fun _ => this⟩
  let η := (a-c).toNat
  have eq : c+η = a := by unfold η; omega
  have bound := word.translated (by omega) ha eq hl ht seg phase init
  by_cases done : hi = b^4
  · have last := word.last
    rw [done] at bound
    have hs : x hi ≤ start b a := by rw [done, start]; omega
    exact ⟨Nat.lt_of_le_of_lt hs room, fun _ => hs⟩
  have := word.small hi (by omega)
  have g : gap b a ≤ 2*(b-1) := by unfold gap; split <;> omega
  exact ⟨by omega, fun h => False.elim (done h)⟩

end Classification.General.PeakWord
