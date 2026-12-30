import Classification.General.LineMargin
import Classification.General.LineLocal
import Classification.General.MatchedCells

/-! Exact portions at the coefficient of an aligned line. Removing
the two prefixes preserves the normalized group for sufficiently deep
time cells, with no restriction on the ratio of the two prefix widths. -/
namespace Classification.General.LinePortion

open Matched

/-- A local portion after removal of the time prefix T and spatial
prefix Z. The clocks l,r are the local ones, after subtraction. -/
structure Lifted (b T Z l r : Nat) (A label : Int) (x : Nat → Nat) : Prop where
  ordered : l ≤ r
  portion : ExactPortion b (coefficient b A T Z) l r (drop T Z x)
  phase : PortionPhase b (coefficient b A T Z) l r (drop T Z x) ((2 : Int)^T*label)

variable {b H lo hi τ w U Y B S M gap E T Z k p j m C G N l r t : Nat}
    {A label cut c : Int} {x y : Nat → Nat}

theorem Lifted.group {row : Obstruction.Row} {g : Nat}
    (seg : Lifted row.b T Z l r A label x) (hr : row ∈ Obstruction.rows)
    (ht : row.b^p ∣ T) (hp : 8 ≤ p) (ok : Group row g label) :
    Projection.Phases row.b (coefficient row.b A T Z) (Group row g) l r (drop T Z x) :=
  ⟨_, rotates_group hr hp g T ht label ok, seg.phase⟩

theorem Interior.absolute (path : Interior lo hi U Y B S M gap x y)
    (left : U+M ≤ t) (right : t+M ≤ U+B) :
    lo ≤ t ∧ t < hi ∧ Y < x t ∧ x t ≤ y t ∧ y t < Y+S ∧ y t ≤ x t+gap := by
  have exactAt := path.state (t-U) (by omega) (by omega)
  rwa [Nat.add_sub_of_le (by omega : U ≤ t)] at exactAt

/-- Extract any pair of aligned subcells, including the case p=j.
The record margins ensure that the true path does not cross either
spatial edge. The two widths used for digit separation may be larger
than the portion being extracted. -/
theorem Interior.extract (path : Interior lo hi U Y B S M gap x y)
    (hb : 2 ≤ b) (hit : PortionHit b A (b^H) lo hi x τ w)
    (phase : PortionPhase b A lo hi x label) (clock : b^p ∣ T) (place : b^j ∣ Z)
    (left : U+M ≤ T+l) (ordered : l ≤ r) (right : T+r+M ≤ U+B) (last : r ≤ b^p)
    (floor : ∀ t, T+l ≤ t → t ≤ T+r → Z ≤ Y ∨ Z+gap ≤ y t)
    (ceiling : ∀ t, T+l ≤ t → t < T+r → y t < Z+b^j) :
    Lifted b T Z l r A label x := by
  have start := path.absolute left (by omega)
  have stop := path.absolute (by omega : U+M ≤ T+r) right
  have low (t : Nat) (hl : T+l ≤ t) (hr : t ≤ T+r) : Z ≤ x t := by
    have := path.absolute (by omega : U+M ≤ t) (by omega)
    have := floor t hl hr
    omega
  have high (t : Nat) (hl : T+l ≤ t) (hr : t < T+r) : x t < Z+b^j := by
    have := path.absolute (by omega : U+M ≤ t) (by omega)
    have := ceiling t hl hr
    omega
  have seg := (hit.portion.restrict start.1 (Nat.le_of_lt stop.2.1)).shift_prefixes hb
    clock place (by omega) (by omega) low high
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at seg
  have norm := normal_drop hb (Nat.le_add_right T l) (low _ (Nat.le_refl _) (by omega))
    (phase _ start.1 (by omega))
  rw [Nat.add_sub_cancel_left] at norm
  exact ⟨ordered, seg, seg.phase hb norm⟩

/-- For the original pivots no additional spatial margin is needed.
Every actual interior input is already in the required digit field. -/
theorem Interior.center (path : Interior lo hi U Y B S M gap x y)
    (hb : 2 ≤ b) (hit : PortionHit b A (b^H) lo hi x τ w)
    (phase : PortionPhase b A lo hi x label) (clock : b^p ∣ U) (place : b^j ∣ Y)
    (span : B ≤ b^p) (width : S ≤ b^j) :
    Lifted b U Y M (B-M) A label x := by
  have := path.inside
  apply path.extract hb hit phase clock place (Nat.le_refl _) (by omega) (by omega) (by omega)
  · exact fun _ _ _ => .inl (Nat.le_refl _)
  intro t ht ht'
  have := path.absolute ht (by omega)
  omega

/-- Sufficient spatial conditions on the line itself. Monotonicity
of the target line reduces the two tests to the endpoints. -/
theorem Interior.subcell (path : Interior lo hi U Y B S M gap x y)
    (line : Band U Y B S E y) (hb : 2 ≤ b) (hit : PortionHit b A (b^H) lo hi x τ w)
    (phase : PortionPhase b A lo hi x label) (clock : b^p ∣ T) (place : b^j ∣ Z)
    (left : U+M ≤ T+l) (ordered : l ≤ r) (right : T+r+M ≤ U+B) (last : r ≤ b^p)
    (floor : B*(Z+gap)+B*E ≤ B*Y + S*(T+l-U))
    (ceiling : B*Y + S*(T+r-U) + B*E < B*(Z+b^j)) :
    Lifted b T Z l r A label x := by
  have room := path.inside
  apply path.extract hb hit phase clock place left ordered right last
  · intro t ht ht'
    have low := line.low (t-U) (by omega)
    rw [Nat.add_sub_of_le (by omega : U ≤ t)] at low
    have := Nat.mul_le_mul_left S (by omega : T+l-U ≤ t-U)
    exact .inr (Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < B))
  intro t ht ht'
  have high := line.high (t-U) (by omega)
  rw [Nat.add_sub_of_le (by omega : U ≤ t)] at high
  have := Nat.mul_le_mul_left S (by omega : t-U ≤ T+r-U)
  exact Nat.lt_of_mul_lt_mul_left (a := B) (by omega)

private theorem local_error (line : Band U Y B S E y) (ht : t ≤ B) {z : Nat}
    (low : Y+z ≤ y (U+t)) (high : y (U+t) ≤ Y+z+gap) :
    ((B : Int)*z-(S : Int)*t).natAbs ≤ B*(E+gap) := by
  have := line.low t ht
  have := line.high t ht
  have hl := Nat.mul_le_mul_left B low
  have hr := Nat.mul_le_mul_left B high
  rw [Nat.mul_add] at hl
  rw [Nat.mul_add, Nat.mul_add] at hr
  rw [← Int.ofNat_mul, ← Int.ofNat_mul, Nat.mul_add]
  omega

/-- The actual translated states follow the same line, with exactly
the original error plus the mesh allowance from the delay argument. -/
theorem Interior.state_error (path : Interior lo hi U Y B S M gap x y)
    (line : Band U Y B S E y) (left : M ≤ t) (right : t+M ≤ B) :
    ((B : Int)*↑(drop U Y x t)-(S : Int)*t).natAbs ≤ B*(E+gap) := by
  have := path.state t left right
  apply local_error line (by omega)
  · unfold drop; omega
  unfold drop
  omega

/-- An interior with two-cell state error supplies a full line witness
when the recorded error is at most one cell. -/
theorem Interior.witness {allow : Int → Prop}
    (path : Interior lo hi U Y (b^p) (b^j) (b^(p-k)) (b^(j-k)+b^(j-k)) x y)
    (line : Band U Y (b^p) (b^j) E y) (hb : 2 ≤ b)
    (hit : PortionHit b A (b^H) lo hi x τ w)
    (phase : PortionPhase b A lo hi x label) (accepted : allow label)
    (rot : Rotates (b^p) allow) (clock : b^p ∣ U) (place : b^j ∣ Y)
    (kp : k ≤ p) (kj : k ≤ j) (he : E ≤ b^(j-k)) :
    Witness b p j k (coefficient b A U Y) allow (drop U Y x) := by
  have lifted := path.center hb hit phase clock place (Nat.le_refl _) (Nat.le_refl _)
  have inputs (t : Nat) (hl : b^(p-k) ≤ t) (hr : t+b^(p-k) ≤ b^p) :
      0 < drop U Y x t ∧ drop U Y x t < b^j := by
    have := path.state t hl hr
    unfold drop
    omega
  have accuracy (t : Nat) (hl : b^(p-k) ≤ t) (hr : t+b^(p-k) ≤ b^p) :=
    Nat.le_trans (path.state_error line hl hr) (Nat.mul_le_mul_left _
      (by omega : E+(b^(j-k)+b^(j-k)) ≤ 3*b^(j-k)))
  refine ⟨kp, kj, path.inside, lifted.portion, ⟨_, rot U clock label accepted, lifted.phase⟩,
    inputs, accuracy, ?_⟩
  have space : b^j*b^(p-k) ≤ b^p*b^(j-k) := by
    rw [← Nat.pow_add, ← Nat.pow_add, show j+(p-k) = p+(j-k) by omega]
    exact Nat.le_refl _
  rw [show 4*b^(j-k) = 3*b^(j-k)+b^(j-k) by omega]
  exact local_band (Nat.le_of_lt path.inside) space
    (fun t l r => Nat.le_of_lt (inputs t l r).2) accuracy

/-- Uniform extraction: fix the coefficient cap c, maximum ratio R
of clock to spatial width, and relative precision b^(-k). A fixed
order cutoff D and reciprocal error tolerance W suffice, independently
of the original height and both prefix locations. -/
theorem extract (hb : 3 ≤ b) (c : Int) (R : Nat) (hk : 2 < b^k) :
    ∃ D W : Nat, k ≤ D ∧ 8 ≤ D ∧ 0 < W ∧
      ∀ {p j H U Y E lo hi τ w : Nat} {A label : Int} {x : Nat → Nat} {allow : Int → Prop},
        D ≤ p → k ≤ j → b^p ≤ R*b^j →
        PortionHit b A (b^H) lo hi x τ w → PortionPhase b A lo hi x label → allow label →
        Rotates (b^p) allow → b^p ∣ U → b^j ∣ Y → coefficient b A U Y ≤ c →
        Band U Y (b^p) (b^j) E (portionRecord (b^H) lo hi x) →
        W*E < b^j → W*crossingFloor b H A ≤ b^j →
        Witness b p j k (coefficient b A U Y) allow (drop U Y x) := by
  have hb2 : 2 ≤ b := by omega
  obtain ⟨cut, C, G, levels⟩ := level_bounds hb (by decide : 0 < 1)
  let K := factor b 1 G k c
  obtain ⟨d, kd, setMargin⟩ := Margin.choose hb2 hk K R
  let W := 2*b^d + 2*K*b^k + 1
  refine ⟨d+8, W, by omega, by omega, by unfold W; omega, ?_⟩
  intro p j H U Y E lo hi τ w A label x allow dp kj ratio hit phase ok rot clock place cap line err floor
  have timeError := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right E (by unfold W; omega : 2*b^d ≤ W)) err
  have floorError := Nat.le_trans
    (Nat.mul_le_mul_right (crossingFloor b H A) (by unfold W; omega : 2*K*b^k ≤ W)) floor
  have margin := setMargin (by omega : d ≤ p) kj ratio timeError floorError
  have path := power_interior levels (by decide) hit line clock kj cap margin
  have he : E ≤ b^(j-k) := by
    have := Nat.pow_le_pow_right (by omega : 0 < b) kd
    have bound := Nat.mul_le_mul_right E (by omega : b^k ≤ 2*b^d)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := k) (by omega : 0 < b))
    rw [Nat.pow_sub_mul_pow _ kj, Nat.mul_comm]
    exact Nat.le_trans bound (Nat.le_of_lt timeError)
  exact path.witness line hb2 hit phase ok rot clock place (by omega) kj he

/-- Arbitrarily precise aligned approximations with a fixed coefficient
and signed difference of the two width exponents. -/
def AlignedBands (b : Nat) (A c v : Int) (allow : Int → Prop) : Prop :=
  ∀ J : Nat, ∃ (p j H U Y E lo hi τ w : Nat) (x : Nat → Nat) (label : Int),
    J ≤ p ∧ J ≤ j ∧ (j : Int)-p = v ∧
    PortionHit b A (b^H) lo hi x τ w ∧ PortionPhase b A lo hi x label ∧ allow label ∧
    b^p ∣ U ∧ b^j ∣ Y ∧ coefficient b A U Y = c ∧
    Band U Y (b^p) (b^j) E (portionRecord (b^H) lo hi x) ∧
    J*E < b^j ∧ J*crossingFloor b H A ≤ b^j

/-- Quantifier form of exact line attainment. The clock and spatial
orders may be required to exceed any fixed lower cutoff. -/
def Realizes (b : Nat) (c v : Int) (allow : Int → Prop) : Prop :=
  ∀ k : Nat, 2 < b^k → ∀ n : Nat, ∃ (p j : Nat) (f : Nat → Nat),
    n ≤ p ∧ n ≤ j ∧ (j : Int)-p = v ∧ Witness b p j k c allow f

variable {v : Int} {allow : Int → Prop}

theorem AlignedBands.realizes_after {p₀ : Nat} (bands : AlignedBands b A c v allow) (hb : 3 ≤ b)
    (rot : ∀ p, p₀ ≤ p → Rotates (b^p) allow) : Realizes b c v allow := by
  intro k hk n
  obtain ⟨D, W, kd, deep, _, build⟩ := extract hb c (b^(-v).toNat) hk
  obtain ⟨p, j, H, U, Y, E, lo, hi, τ, w, x, label, dp, dj, diff, hit, phase, ok,
      clock, place, coeff, line, err, floor⟩ := bands (D+W+n+p₀)
  have ratio : b^p ≤ b^(-v).toNat * b^j := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have he := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right E (by omega : W ≤ D+W+n+p₀)) err
  have hf := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : W ≤ D+W+n+p₀)) floor
  have actual := build (by omega) (by omega) ratio hit phase ok (rot p (by omega)) clock place
    (by omega : coefficient b A U Y ≤ c) line he hf
  rw [coeff] at actual
  exact ⟨p, j, drop U Y x, by omega, by omega, diff, actual⟩

theorem AlignedBands.realizes (bands : AlignedBands b A c v allow) (hb : 3 ≤ b)
    (rot : ∀ p, 8 ≤ p → Rotates (b^p) allow) : Realizes b c v allow :=
  bands.realizes_after hb rot

theorem AlignedBands.group {row : Obstruction.Row} {g : Nat}
    (bands : AlignedBands row.b A c v (Group row g)) (hr : row ∈ Obstruction.rows) :
    Realizes row.b c v (Group row g) := by
  have := (Obstruction.row_radix hr).1
  exact bands.realizes (by omega) (fun _ hp => rotates_group hr hp g)

/-- At the retained endpoints the initial value is at most four
output mesh cells, and the terminal value misses the top by at most four. -/
theorem Witness.endpoints {f : Nat → Nat} (path : Witness b p j k c allow f) (hb : 2 ≤ b) :
    f (b^(p-k)) ≤ 4*b^(j-k) ∧ b^j ≤ f (b^p-b^(p-k))+4*b^(j-k) := by
  have inside := path.inside
  have kp := path.time
  have kj := path.position
  have bp : 0 < b^p := Nat.pow_pos (by omega)
  have left := path.accuracy (b^(p-k)) (Nat.le_refl _) (by omega)
  have right := path.accuracy (b^p-b^(p-k)) (by omega) (by omega)
  have change : b^j*b^(p-k) = b^p*b^(j-k) := by
    rw [← Nat.pow_add, ← Nat.pow_add, show j+(p-k) = p+(j-k) by omega]
  rw [← Int.ofNat_mul, ← Int.ofNat_mul, Nat.mul_left_comm (b^p) 3] at left right
  rw [change] at left
  have sum : b^p*b^j = b^j*(b^p-b^(p-k)) + b^p*b^(j-k) := by
    rw [← change, ← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_comm]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ bp
    rw [Nat.mul_left_comm (b^p) 4]
    omega
  apply Nat.le_of_mul_le_mul_left _ bp
  rw [Nat.mul_add, Nat.mul_left_comm (b^p) 4]
  omega

/-- A group admitting the line cannot satisfy a uniform linear peak
bound at the same coefficient, regardless of the signed slope exponent. -/
theorem Realizes.not_peak (line : Realizes b c v allow) (hb : 2 ≤ b) (K : Nat) :
    ¬ PeakAt b c K allow := by
  intro peak
  let k := 5*K+4
  have large := pow_grows hb k
  obtain ⟨p, j, f, _, _, _, path⟩ := line k (by unfold k at *; omega) 0
  obtain ⟨small, top⟩ := path.endpoints hb
  obtain ⟨u, ok, norm⟩ := path.labels
  have := path.inside
  have endpt := peak (by omega) path.exactSteps ok norm
  have pos : 0 < b^(j-k) := Nat.pow_pos (by omega)
  have cap := Nat.mul_le_mul_left K (by omega : f (b^(p-k))+1 ≤ 5*b^(j-k))
  rw [Nat.mul_left_comm K 5] at cap
  have impossible := Nat.mul_lt_mul_of_pos_right large pos
  rw [Nat.mul_comm (b^k), Nat.pow_sub_mul_pow b path.position] at impossible
  rw [show k*b^(j-k) = 5*(K*b^(j-k)) + 4*b^(j-k) by
    change (5*K+4)*b^(j-k) = _
    rw [Nat.add_mul, Nat.mul_assoc]] at impossible
  omega

theorem Realizes.coefficient_lower (line : Realizes b c v allow) (hb : 2 ≤ b)
    {d : Int} {K : Nat} (low : LinearPeak b d K allow) : d ≤ c := by
  apply Int.le_of_not_gt
  intro small
  apply line.not_peak hb K
  intro p lo hi x order steps ok phase
  exact low (by omega : c ≤ d-1) order steps ok phase

end Classification.General.LinePortion
