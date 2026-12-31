import Classification.General.UnitEval
import Classification.General.UnitWindow

/-! Upper comparisons with restarts at 16D and entries at 17D.
All statements below apply to exact portions and to arbitrary
nonnegative decreases of the verified coefficient. -/
namespace Classification.General.UnitEval

open PeakWord

variable {b m lo hi t z entry exit η : Nat} {a c p q : Int} {x : Nat → Nat}

theorem room (hb : 43 ≤ b) : start b < b^4 := by
  have le := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 4)
  have := Nat.mul_le_mul_right b hb
  rw [Nat.pow_two] at le
  unfold start
  omega

theorem head (hb : 43 ≤ b) (low : z ≤ start b) : z+digits b z ≤ start b+(b-1) := by
  have base : 2 ≤ b := by omega
  have mod := Nat.mod_lt z (by omega : 0 < b)
  have eq := Nat.div_add_mod z b
  unfold start at *
  have row := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by omega : z < 17*b)
  rw [digits_eq base z,digits_small base _ (by omega : z/b < b)]
  by_cases last : z/b = 16
  · rw [last,Nat.mul_comm b 16] at eq
    omega
  have prev := Nat.mul_le_mul_left b (by omega : z/b ≤ 15)
  rw [Nat.mul_comm b 15] at prev
  omega

theorem below_shift (hb : 2 ≤ b) (cost : c+η ≤ 1) (small : z < η) :
    Chart.positive b c t z ≤ η := by
  have h := digit_translate hb 0 z
  rw [Nat.zero_add,digits_zero] at h
  unfold Chart.positive
  omega

theorem invariant (hb : 43 ≤ b) (cheap : c+η ≤ -↑(b-1 : Nat))
    (input : z ≤ start b+η) :
    Chart.positive b c t z ≤ ↑(start b+η : Nat) ∧
    (c+η ≤ 1-2*↑(b-1 : Nat) → 0 < t → Chart.positive b c t z ≤ ↑(floor b+η : Nat)) := by
  have base : 2 ≤ b := by omega
  by_cases small : z < η
  · have h := below_shift (t:=t) (c:=c) base (by omega) small
    exact ⟨by omega,by intros; omega⟩
  have h := head hb (by omega : z-η ≤ start b)
  have add := digit_translate base (z-η) η
  rw [Nat.sub_add_cancel (by omega : η ≤ z)] at add
  unfold Chart.positive
  refine ⟨by omega,?_⟩
  intro low pos
  have nz : digits b t ≠ 0 :=
    fun h => Nat.ne_of_gt pos ((TerminatingLimit.digits_zero_iff base _).mp h)
  unfold start floor at *
  omega

theorem cheap_run (hb : 43 ≤ b) (cheap : c+η ≤ -↑(b-1 : Nat))
    (order : lo ≤ hi) (seg : ExactPortion b c lo hi x)
    (init : x lo ≤ floor b+η ∨ (lo = 0 ∧ x lo ≤ start b+η)) :
    x hi ≤ start b+η ∧
      (c+η ≤ 1-2*↑(b-1 : Nat) → 2 ≤ hi → x hi ≤ floor b+η) := by
  have le : floor b ≤ start b := by unfold floor start; omega
  have all (t) (l : lo ≤ t) (u : t ≤ hi) : x t ≤ start b+η := by
    induction t with
    | zero => rw [show 0=lo by omega]; omega
    | succ t ih =>
      by_cases eq : t+1=lo
      · rw [eq]; omega
      have h := (invariant (t:=t) hb cheap (ih (by omega) (by omega))).1
      have := seg t (by omega) u
      omega
  refine ⟨all _ order (Nat.le_refl _),?_⟩
  intro low top
  by_cases eq : lo = hi
  · rw [← eq]; omega
  have h := (invariant (t:=hi-1) hb cheap (all (hi-1) (by omega) (by omega))).2 low (by omega)
  have step := seg (hi-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ hi)] at step
  omega

theorem cell_bound (hb : 43 ≤ b) (price : a ≤ 1) (shift : c+η = a)
    (order : lo ≤ hi) (stop : hi ≤ b^2)
    (seg : ExactPortion b c lo hi x) (phase : PortionPhase b c lo hi x p)
    (congr : p%↑(b-1) = q%↑(b-1))
    (init : x lo ≤ floor b+η ∨ (lo=0 ∧ x lo ≤ entry+η))
    (check : cell b a q entry ≤ exit) (fit : exit < b^4) :
    x hi < b^4+η ∧ (hi = b^2 → x hi ≤ exit+η) := by
  have base : 2 ≤ b := by omega
  obtain ⟨y,first,restart,step,small,last⟩ :=
    evaluateAt_sound base (by unfold floor; omega : b-1 ≤ floor b) (Nat.le_max_left _ entry)
      fit (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 4))
      (fast4_envelope (by omega)) check
  have good (t : Nat) (l : lo ≤ t) (u : t ≤ hi) (ge : η ≤ x t) :
      Chart.Normal b a ⟨t,↑(x t-η)⟩ q :=
    (shift_phase shift ge (phase _ l u)).congr congr
  have atStart : x lo ≤ y lo+η := by
    by_cases low : x lo < η
    · omega
    have label := good lo (Nat.le_refl _) order (by omega)
    rcases init with h|⟨z,h⟩
    · have := restart lo (by omega) _ (by omega : x lo-η ≤ floor b) label
      omega
    subst lo
    have := first _ (by omega : x 0-η ≤ max (floor b) entry) label
    omega
  have bound (t) (l : lo ≤ t) (u : t ≤ hi) : x t ≤ y t+η := by
    induction t with
    | zero => rwa [show 0=lo by omega]
    | succ t ih =>
      by_cases eq : t+1=lo
      · rwa [eq]
      have prev := ih (by omega) (by omega)
      have h := seg t (by omega) u
      by_cases low : x t < η
      · have := below_shift (t:=t) (c:=c) base (by omega) low
        omega
      have test := step t (by omega) _ (by omega : x t-η ≤ y t)
        (good _ (by omega) (by omega) (by omega))
      have digits := digit_translate base (x t-η) η
      rw [Nat.sub_add_cancel (by omega : η ≤ x t)] at digits
      unfold Chart.positive at h test
      omega
  have endpt := bound _ order (Nat.le_refl _)
  by_cases eq : hi=b^2
  · subst hi
    exact ⟨by omega,fun _ => by omega⟩
  have := small hi (by omega)
  exact ⟨by omega,by omega⟩

end Classification.General.UnitEval
