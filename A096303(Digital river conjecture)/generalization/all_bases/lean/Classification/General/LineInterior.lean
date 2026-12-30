import Classification.General.LevelCrossing
import Classification.General.TimingPortion
import Classification.General.ShiftedPortion

/-! Extract the true states behind a rising record. The finite delay
estimate at an aligned spatial level rules out falls below that level
when the record increases again soon. This works for different widths
on the time and position axes. -/
namespace Classification.General.LinePortion

/-- A record on [U,U+B] follows the line from Y to Y+S to within E
position units. The two inequalities are the unsigned form of the
absolute error after multiplication by B. -/
structure Band (U Y B S E : Nat) (y : Nat → Nat) : Prop where
  low : ∀ t ≤ B, B*Y + S*t ≤ B*y (U+t) + B*E
  high : ∀ t ≤ B, B*y (U+t) ≤ B*Y + S*t + B*E

/-- Time margin M, observation delay N, spatial mesh Q, growth
multiplier K and jump allowance F. -/
structure Margin (B S E M N Q K F : Nat) : Prop where
  inside : M+M < B
  short : N ≤ M
  rise : 2*(B*E) < S*N
  space : B*Q ≤ S*M
  cost : K*(F+N) ≤ Q

/-- Throughout the central interval, the original path is active,
strictly inside the spatial cell and within gap of its running record. -/
structure Interior (lo hi U Y B S M gap : Nat) (x y : Nat → Nat) : Prop where
  inside : M+M < B
  state : ∀ t, M ≤ t → t+M ≤ B →
    lo ≤ U+t ∧ U+t < hi ∧ Y < x (U+t) ∧ x (U+t) ≤ y (U+t) ∧
      y (U+t) < Y+S ∧ y (U+t) ≤ x (U+t)+gap

variable {b H lo hi τ w U Y B S E M N Q K F k p j i u v t m C G : Nat}
    {A cut c : Int} {x y : Nat → Nat}

theorem Band.of_signed
    (err : ∀ t ≤ B, ((B : Int)*((y (U+t) : Int)-Y) - (S : Int)*t).natAbs ≤ B*E) :
    Band U Y B S E y := by
  constructor <;> intro t ht <;> have h := err t ht <;>
    rw [Int.mul_sub, ← Int.ofNat_mul, ← Int.ofNat_mul, ← Int.ofNat_mul] at h <;> omega

theorem Band.rise (line : Band U Y B S E y) (hu : u ≤ v) (hv : v ≤ B)
    (strict : 2*(B*E) < S*(v-u)) : y (U+u) < y (U+v) := by
  have := line.high u (Nat.le_trans hu hv)
  have := line.low v hv
  rw [Nat.mul_sub] at strict
  exact Nat.lt_of_mul_lt_mul_left (a := B) (by omega)

theorem Band.central (line : Band U Y B S E y) (margin : Margin B S E M N Q K F)
    (left : M ≤ t) (right : t+M ≤ B) :
    y U < y (U+t) ∧ y (U+t) < y (U+t+N) ∧
      Y+Q < y (U+t+N) ∧ y (U+t) < Y+S := by
  have short := margin.short
  have inc := margin.rise
  have space := margin.space
  have grow := Nat.mul_le_mul_left S (by omega : N ≤ t)
  have room := Nat.mul_le_mul_left S (by omega : t+N ≤ B)
  rw [Nat.mul_add, Nat.mul_comm S B] at room
  have here := line.low t (by omega)
  have low := line.low (t+N) (by omega)
  have high := line.high t (by omega)
  have start := line.high 0 (Nat.zero_le _)
  simp only [Nat.mul_zero, Nat.add_zero] at start
  rw [Nat.mul_add S t N, ← Nat.add_assoc U] at low
  have := Nat.mul_le_mul_left S left
  refine ⟨Nat.lt_of_mul_lt_mul_left (a := B) (by omega),
    Nat.lt_of_mul_lt_mul_left (a := B) (by omega), ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := B)
    rw [Nat.mul_add B Y]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := B)
  rw [Nat.mul_add B Y]
  omega

/-- A rise of the record brackets actual clocks strictly between the
constant left and right extensions. -/
theorem active (hit : PortionHit b A (b^H) lo hi x τ w)
    (before : portionRecord (b^H) lo hi x U < portionRecord (b^H) lo hi x t)
    (after : portionRecord (b^H) lo hi x t < portionRecord (b^H) lo hi x v) :
    lo < t ∧ t < hi := by
  obtain ⟨l, r, _, lt, right, left, _⟩ := hit.record_segment before
  obtain ⟨l', r', low, lt', _, _, high, _⟩ := hit.record_segment after
  omega

/-- If the record must reach a high level again within N clocks, a fall
at u below Y would contradict the quantitative delay at that level. -/
theorem above_level (L : LevelBounds b m cut C G)
    (hit : PortionHit b A (b^H) lo hi x τ w) (present : lo ≤ u)
    (left : i*b^p ≤ u) (right : u+N ≤ (i+1)*b^p)
    (rise : portionRecord (b^H) lo hi x u < portionRecord (b^H) lo hi x (u+N))
    (gap : Y + G*b^((cellCoefficient b i Y A).toNat/m)*(crossingFloor b H A+N) <
      portionRecord (b^H) lo hi x (u+N)) :
    Y < x u := by
  obtain ⟨l, r, hl, hlt, hr, _, stop, _, high, _⟩ := hit.record_segment rise
  have seg : CellSegment b i p H u r A x := by
    refine ⟨by omega, left, by omega, ?_, ?_⟩
    · intro t tl th
      exact hit.below _ (by omega) (by omega)
    intro t tl th
    have := hit.portion t (by omega) (by omega)
    unfold Chart.positive at this
    omega
  apply Nat.lt_of_not_ge
  intro below
  have := L.delay seg below (Nat.lt_of_lt_of_le gap high)
  omega

/-- Uniform growth factor for the pivot and for pivots whose extra
spatial prefix contains at most k base-b digits. -/
def factor (b m G k : Nat) (c : Int) := G*b^((c + ↑((b-1)*k)).toNat/m)

private theorem sublevel_cost (hb : 2 ≤ b) (hm : 0 < m) (hi : U = i*b^p)
    (cap : Matched.coefficient b A U Y ≤ c) {z : Nat} (hz : z < b^k) (j : Nat) :
    G*b^((cellCoefficient b i (Y+z*b^j) A).toNat/m) ≤ factor b m G k c := by
  have extra := digits_add_le b Y (z*b^j)
  rw [digits_shift hb] at extra
  have := digits_power_bound hb hz
  rw [Matched.coefficient, hi, digits_shift hb] at cap
  unfold factor cellCoefficient
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by omega)
  apply (Nat.le_div_iff_mul_le hm).mpr
  exact Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)

/-- On every clock of the central interval the actual path is present,
lies strictly above Y, and trails the record by at most two mesh cells.
No relation between the two integer widths is required. -/
theorem interior (L : LevelBounds b m cut C G) (hm : 0 < m)
    (hit : PortionHit b A (b^H) lo hi x τ w)
    (line : Band U Y B S E (portionRecord (b^H) lo hi x))
    (clock : b^p ∣ U) (span : B ≤ b^p) (mesh : S ≤ b^k*b^j)
    (cap : Matched.coefficient b A U Y ≤ c)
    (margin : Margin B S E M N (b^j) (factor b m G k c) (crossingFloor b H A)) :
    Interior lo hi U Y B S M (b^j+b^j) x (portionRecord (b^H) lo hi x) := by
  have hb := L.base
  have hb2 : 2 ≤ b := by omega
  have pos : 0 < b^j := Nat.pow_pos (by omega)
  obtain ⟨i, hi'⟩ := clock
  rw [Nat.mul_comm] at hi'
  refine ⟨margin.inside, ?_⟩
  intro t left right
  obtain ⟨prev, next, high, upper⟩ := line.central margin left right
  obtain ⟨here, before⟩ := active hit prev next
  have cost (z : Nat) (hz : z < b^k)
      (room : Y+z*b^j+b^j < portionRecord (b^H) lo hi x (U+t+N)) : Y+z*b^j < x (U+t) := by
    have lim := Nat.le_trans
      (Nat.mul_le_mul_right (crossingFloor b H A+N) (sublevel_cost hb2 hm hi' cap hz j))
      margin.cost
    have := margin.short
    apply above_level L hit (Nat.le_of_lt here) (by omega : i*b^p ≤ U+t) _ next
    · omega
    rw [Nat.succ_mul]
    omega
  have above : Y < x (U+t) := by
    simpa only [Nat.zero_mul, Nat.add_zero] using
      cost 0 (Nat.pow_pos (by omega)) (by simpa only [Nat.zero_mul, Nat.add_zero] using high)
  have major := hit.record_majorizes (Nat.le_of_lt here) before
  refine ⟨Nat.le_of_lt here, before, above, major, upper, ?_⟩
  by_cases low : portionRecord (b^H) lo hi x (U+t) < Y+b^j
  · omega
  have eq : (portionRecord (b^H) lo hi x (U+t)-Y-b^j)+(Y+b^j) =
      portionRecord (b^H) lo hi x (U+t) := by
    rw [Nat.sub_sub, Nat.sub_add_cancel (Nat.le_of_not_lt low)]
  let z := (portionRecord (b^H) lo hi x (U+t)-Y-b^j) / b^j
  have hz : z < b^k := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    omega
  have near := Nat.div_add_mod (portionRecord (b^H) lo hi x (U+t)-Y-b^j) (b^j)
  change b^j*z + _ = _ at near
  rw [Nat.mul_comm (b^j) z] at near
  have rem := Nat.mod_lt (portionRecord (b^H) lo hi x (U+t)-Y-b^j) pos
  have le : Y+z*b^j+b^j ≤ portionRecord (b^H) lo hi x (U+t) := by
    rw [Nat.add_comm Y, Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _) (Nat.le_of_eq eq)
  have := cost z hz (Nat.lt_of_le_of_lt le next)
  omega

/-- Specialized to two aligned powers. The output mesh has k further
digits of resolution. -/
theorem power_interior (L : LevelBounds b m cut C G) (hm : 0 < m)
    (hit : PortionHit b A (b^H) lo hi x τ w)
    (line : Band U Y (b^p) (b^j) E (portionRecord (b^H) lo hi x))
    (clock : b^p ∣ U) (hk : k ≤ j) (cap : Matched.coefficient b A U Y ≤ c)
    (margin : Margin (b^p) (b^j) E M N (b^(j-k)) (factor b m G k c) (crossingFloor b H A)) :
    Interior lo hi U Y (b^p) (b^j) M (b^(j-k)+b^(j-k)) x (portionRecord (b^H) lo hi x) := by
  apply interior L hm hit line clock (Nat.le_refl _) _ cap margin
  rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  exact Nat.le_refl _

end Classification.General.LinePortion
