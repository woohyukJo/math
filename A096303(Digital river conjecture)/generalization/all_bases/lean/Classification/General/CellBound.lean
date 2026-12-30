import Classification.General.GradeSum
import Classification.General.CellPrice
import Classification.General.AlignedCoverMass
import Classification.General.LevelCrossing

/-!
A common bound on all spatial cells of a given grade. At fixed time
resolution, the last passage estimate is needed only through a fixed
number of additional spatial digits. The remaining cells are paid for
by depth alone.
-/
namespace Classification.General.CellPrice

open Mass AlignedCover AlignedPrice

variable {b H h res i lo hi m l C G a w : Nat} {A cut : Int} {z : Weight}
  {x : Nat → Nat} {cs : List Cell} {c : Cell}

def tag (b m l h i : Nat) (c : Cell) : Nat :=
  grade b m l h (i*b^h) c.start c.order

def priceCap (z : Weight) (A cut : Int) := z.q^((A-cut).toNat)

def countCap (b l G : Nat) (A : Int) :=
  2*(b-1)*l + G*b^(A.toNat+1)*2

/-- The physical jump floor is negligible even at a fixed finer
resolution d. The cutoff is uniform in the choice of time cell. -/
theorem crossing_room (hb : 2 ≤ b) (A : Int) (C res d : Nat) :
    ∃ h₀ : Nat, ∀ h ≥ h₀, d ≤ h ∧
      C * crossingFloor b (res+h) A < b^(h-d) := by
  obtain ⟨t, large⟩ := affine_pow hb (C*(b-1)) (C*((b-1)*(res+d)+A.toNat))
  refine ⟨t+d,?_⟩
  intro h hh
  have diff : crossingFloor b (res+h) A =
      (b-1)*(h-d)+((b-1)*(res+d)+A.toNat) := by
    unfold crossingFloor
    rw [← Nat.add_assoc, ← Nat.mul_add, show h-d+(res+d)=res+h by omega]
  rw [diff,Nat.mul_add,← Nat.mul_assoc]
  exact ⟨by omega,large _ (by omega)⟩

/-- Per-cell price bound, including the last digits where the height
of a fresh crossing need not be small compared with the spatial cell. -/
theorem component (hz : z.Valid) (units : Units b z m l) (L : LevelBounds b m cut C G)
    (seg : CellSegment b i h (res+h) lo hi A x)
    (itop : i*b^h+b^h ≤ b^(res+h))
    (low : x lo ≤ a) (high : w ≤ x hi)
    (p : Cover b (res+h) h a w cs) (mem : c ∈ cs)
    (room : C * crossingFloor b (res+h) A < b^(h-l*z.q^((b-1)*res))) :
    (2*b)^tag b m l h i c * c.mass b (cumulative z b (res+h)) ≤
      priceCap z A cut * increment z b (res+h) (i*b^h) h := by
  have fit := (p.cells _ mem).toFits
  have hu := Nat.dvd_mul_left (b^h) i
  have finish : c.start+b^c.order ≤ b^(res+h) := Nat.le_trans fit.right p.top
  apply discounted p.base hz units fit.aligned hu finish itop fit.level
  by_cases hd : l*z.q^((b-1)*res) ≤ h-c.order
  · exact .inr (deep p.base hz units.ld hu itop hd)
  have near : h-l*z.q^((b-1)*res) ≤ c.order := by omega
  have width := Nat.lt_of_lt_of_le room (Nat.pow_le_pow_right (by have := p.base; omega) near)
  have right : c.start + b^c.order ≤ w := fit.right
  have forced := L.necessary (Y:=c.start) seg (Nat.le_trans low fit.left) (by omega)
  left
  unfold cellCoefficient at forced
  rw [digits_shift p.base]
  omega

theorem quotient {a x d : Nat} (hm : 0 < m) (h : x/m ≤ d) : x+a ≤ m*(a+1+d) := by
  have hx : x < m*(d+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_of_le h)
  have ha := Nat.le_mul_of_pos_left a hm
  rw [show a+1+d = a+(d+1) by omega,Nat.mul_add]
  omega

/-- Selected full cells are among the last O(b^p) possible positions
relative to the end of the record, with an explicit constant. -/
theorem distance {p : Nat} (hm : 0 < m) (L : LevelBounds b m cut C G)
    (seg : CellSegment b i h H lo hi A x) (low : x lo ≤ a) (high : w ≤ x hi)
    (cv : Cover b H h a w cs) (mem : c ∈ cs)
    (same : tag b m l h i c ≤ p) (room : crossingFloor b H A ≤ b^h) :
    w ≤ c.start + (G*b^(A.toNat+1)*2*b^p)*b^h := by
  have hb := cv.base
  have fit := (cv.cells _ mem).toFits
  have step := L.growth (Y:=c.start) seg room (by have := fit.left; omega)
  have span := seg.span
  have ex : (digits b c.start - digits b i)/m ≤ p := by
    unfold tag grade at same
    rw [digits_shift hb] at same
    exact Nat.le_trans (Nat.le_max_left _ _) same
  have height : (cellCoefficient b i c.start A).toNat/m ≤ A.toNat+1+p := by
    have v := quotient (a:=A.toNat) hm ex
    have le : (cellCoefficient b i c.start A).toNat ≤ m*(A.toNat+1+p) := by
      unfold cellCoefficient
      omega
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_div_le _ _) le) hm
  have hmul :=
    Nat.mul_le_mul (Nat.mul_le_mul_left G (Nat.pow_le_pow_right (by omega : 0 < b) height))
      (show b^h+(hi-lo) ≤ 2*b^h by omega)
  have upper : G*b^(A.toNat+1+p)*(2*b^h) = (G*b^(A.toNat+1)*2*b^p)*b^h := by
    rw [Nat.pow_add b (A.toNat+1)]
    ac_rfl
  rw [upper] at hmul
  exact Nat.le_trans high (Nat.le_trans step (Nat.add_le_add_left hmul _))

theorem count (hm : 0 < m) (hl : 0 < l) (L : LevelBounds b m cut C G)
    (seg : CellSegment b i h H lo hi A x) (low : x lo ≤ a) (high : w ≤ x hi)
    (cv : Cover b H h a w cs) (room : crossingFloor b H A ≤ b^h)
    (p : Nat) :
    (cs.filter (fun c => tag b m l h i c == p)).length ≤ countCap b l G A * b^p := by
  let n := l*b^p
  rw [countCap,Nat.add_mul,Nat.mul_assoc (2*(b-1)) l]
  apply cv.band_count (n:=n)
  · intro q _ same
    have he : (h-q.order)/l ≤ p :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_eq (eq_of_beq same))
    have bound := quotient (a:=0) hl he
    have hp : 0+1+p ≤ b^p := by have := pow_grows cv.base p; omega
    have := Nat.mul_le_mul_left l hp
    unfold n
    omega
  · intro q hq _ test
    exact distance hm L seg low high cv hq (Nat.le_of_eq (eq_of_beq test)) room

theorem budget (hz : z.Valid) (scale : Units b z m l) (L : LevelBounds b m cut C G)
    (seg : CellSegment b i h (res+h) lo hi A x)
    (itop : i*b^h+b^h ≤ b^(res+h))
    (low : x lo ≤ a) (high : w ≤ x hi)
    (cv : Cover b (res+h) h a w cs)
    (room : C * crossingFloor b (res+h) A < b^(h-l*z.q^((b-1)*res))) :
    GradeSum.Budget b (countCap b l G A) (priceCap z A cut)
      (increment z b (res+h) (i*b^h) h) cs
      (tag b m l h i) (Cell.mass b (cumulative z b (res+h))) := by
  have hb := cv.base
  have start := Nat.le_mul_of_pos_left (crossingFloor b (res+h) A) L.positive
  have cmp := Nat.pow_le_pow_right (by omega : 0 < b) (Nat.sub_le h (l*z.q^((b-1)*res)))
  refine ⟨hb,count scale.md scale.ld L seg low high cv (by omega),?_⟩
  intro c mem
  exact component hz scale L seg itop low high cv mem room

/-- A grade cutoff bounds both the extra spatial depth and the digit
cost. At a fixed coarse resolution sufficiently many steps remain to
force the lower coefficient too. -/
theorem grade_bounds {p : Nat} (hm : 0 < m) (hl : 0 < l)
    (hb : 2 ≤ b) (small : tag b m l h i c < p) :
    h < c.order+p*l ∧ digits b c.start < digits b i+p*m := by
  unfold tag grade at small
  rw [digits_shift hb] at small
  have hd := (Nat.div_lt_iff_lt_mul hl).mp
    (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) small)
  have hv := (Nat.div_lt_iff_lt_mul hm).mp
    (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) small)
  omega

end Classification.General.CellPrice
