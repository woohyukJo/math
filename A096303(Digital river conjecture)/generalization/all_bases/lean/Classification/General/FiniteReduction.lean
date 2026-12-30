import Classification.General.EarlyRectangle
import Classification.General.ObstructionData

/-!
Conditional reduction of FiniteEntrance to physical paths in the checked
rows. The table supplies coverage and the terminal obstruction test.
The open input `RowSuccess` includes the placement of a merged finite list,
the last-hold estimates, and the passage from block one to that list.
-/

namespace Classification.General

namespace FiniteEntrance

/-- The stable negative lift of the common shifted phase belongs to this row. -/
structure RowPair (r : Obstruction.Row) (e x y : Nat) : Prop where
  left : Permitted e x
  right : Permitted e y
  equal : (x + e) % (r.b - 1) = (y + e) % (r.b - 1)
  nonzero : (x + e) % (r.b - 1) ≠ 0
  phase : ∃ k < r.ell, (2 ^ k * r.x + (x + e)) % (r.b - 1) = 0

variable {r : Obstruction.Row} {b e x y P Y T W : Nat}

theorem RowPair.both (p : RowPair r e x y) :
    ∃ k < r.ell, (2 ^ k * r.x + (x + e)) % (r.b - 1) = 0 ∧
      (2 ^ k * r.x + (y + e)) % (r.b - 1) = 0 := by
  obtain ⟨k, hk, he⟩ := p.phase
  refine ⟨k, hk, he, ?_⟩
  rw [← Nat.add_mod_mod, ← p.equal, Nat.add_mod_mod, he]

/-- The left endpoint of block j, with block zero immediately before Y. -/
def blockStart (P Y j : Nat) : Nat := Y - (j + 1) * (P * P)

/-- A path crosses the left endpoint of block j for the first time, lands
inside that block and satisfies the indicated acceptance test there. -/
def Accepted (b e P Y x : Nat) (accept : Nat → Nat → Prop) (j : Nat) : Prop :=
  ∃ t : Nat, blockStart P Y j ≤ term b e x t ∧
    term b e x t < blockStart P Y j + P * P ∧
    (∀ s, s < t → term b e x s < blockStart P Y j) ∧ accept j (term b e x t)

/-- Both positions are in one physical cell. This can also happen
when a negative signed depth returns to the ordinary chart. -/
def HoldAt (b e P Y x j t : Nat) : Prop :=
  ∃ c < P, blockStart P Y j + c * P ≤ term b e x t ∧
    term b e x (t + 1) < blockStart P Y j + (c + 1) * P

/-- Mark only signed repetitions. The predicate cannot be recovered just
from the two physical cell numbers. -/
def LastMarked (mark : Nat → Nat → Prop) (j t : Nat) : Prop :=
  mark j t ∧ ∀ s, mark j s → s ≤ t

private theorem positive_digits (hb : 2 ≤ b) (hx : 0 < x) : 0 < digits b x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [digits_eq hb]
    by_cases h : 0 < x / b
    · have := ih _ (Nat.div_lt_self hx hb) h
      omega
    · have hd := Nat.div_add_mod x b
      rw [Nat.eq_zero_of_not_pos h, Nat.mul_zero] at hd
      omega

/-- Every permitted path advances at least one unit per step. -/
theorem path_growth (hb : 2 ≤ b) (hx : Permitted e x) (t : Nat) :
    x + t ≤ term b e x t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [term, step]
    rcases permittedTerm hx b t with he | hp
    · omega
    · have := positive_digits hb hp
      omega

private theorem bounded_last {Q : Nat → Prop} (some : ∃ t, Q t) (N : Nat)
    (bound : ∀ t, Q t → t ≤ N) : ∃ t, Q t ∧ ∀ s, Q s → s ≤ t := by
  induction N with
  | zero =>
    obtain ⟨t, ht⟩ := some
    exact ⟨t, ht, fun s hs => Nat.le_trans (bound s hs) (Nat.zero_le t)⟩
  | succ N ih =>
    by_cases h : Q (N+1)
    · exact ⟨N+1, h, bound⟩
    · apply ih
      intro t ht
      have hne : t ≠ N+1 := fun he => h (he ▸ ht)
      have := bound t ht
      omega

theorem last_marked (hb : 2 ≤ b) (hx : Permitted e x) {j : Nat}
    {mark : Nat → Nat → Prop} (raw : ∀ t, mark j t → HoldAt b e P Y x j t)
    (some : ∃ t, mark j t) : ∃ t, LastMarked mark j t := by
  apply bounded_last some (blockStart P Y j + P * P)
  intro t ht
  obtain ⟨c, hc, _, hupper⟩ := raw t ht
  have hclock := Nat.mul_le_mul_right P (show c+1 ≤ P from hc)
  have hpath := path_growth hb hx (t+1)
  omega

/-- A physical passage supplies the input of the combinatorial argument,
and passing the test at block one leads to a bounded window in block zero. -/
def PhysicalPath (r : Obstruction.Row) (e P Y x T W : Nat) : Prop :=
  ∃ (accept : Nat → Nat → Prop) (event : Nat → Nat → Nat → Prop),
    Obstruction.Passage r.table r.J
      (fun j => ¬ Accepted r.b e P Y x accept j) event ∧
    (Accepted r.b e P Y x accept 1 → EarlyHit r.b e P Y T W x)

/-- Local obligations for constructing a path proof. The first implication
only needs some hold. Numerical labels and the time test concern the last
one, and the time test is restricted to surviving column entries below J. -/
theorem PhysicalPath.of_estimates (hb : 2 ≤ r.b) (hx : Permitted e x)
    (mark : Nat → Nat → Prop)
    (raw : ∀ j t, mark j t → HoldAt r.b e P Y x j t)
    (accept : Nat → Nat → Prop) (tag : Nat → Nat → Nat → Nat → Prop)
    (force : ∀ j, 2 ≤ j → j ≤ r.J → ¬ Accepted r.b e P Y x accept (j-1) →
      ∃ t, mark j t)
    (label : ∀ j t, 2 ≤ j → j ≤ r.J → ¬ Accepted r.b e P Y x accept (j-1) →
      LastMarked mark j t → ∃ i a, tag j t i a ∧ a ∈ Obstruction.labels r.table j i)
    (transfer : ∀ j t i a, 2 ≤ j → j < r.J → ¬ Accepted r.b e P Y x accept (j-1) →
      LastMarked mark j t → tag j t i a →
      a ∈ Obstruction.entries (Obstruction.column r.table j) i →
      ¬ Accepted r.b e P Y x accept j ∧
        ∀ s k u, LastMarked mark (j+1) s → tag (j+1) s k u →
          Obstruction.nextGroup r.table k = i ∧ u ≤ a+1)
    (capture : Accepted r.b e P Y x accept 1 → EarlyHit r.b e P Y T W x) :
    PhysicalPath r e P Y x T W := by
  refine ⟨accept, fun j i a => ∃ t, LastMarked mark j t ∧
    ¬ Accepted r.b e P Y x accept (j-1) ∧ tag j t i a, ⟨?_, ?_⟩, capture⟩
  · intro j hj hj' miss
    obtain ⟨t, last⟩ := last_marked hb hx (raw j) (force j hj hj' miss)
    obtain ⟨i, a, mark, ha⟩ := label j t hj hj' miss last
    exact ⟨i, a, ⟨t, last, miss, mark⟩, ha⟩
  · rintro j i a hj hj' ⟨t, last, miss, mark⟩ ha
    obtain ⟨bad, next⟩ := transfer j t i a hj hj' miss last mark ha
    refine ⟨bad, ?_⟩
    rintro k u ⟨s, last', _, mark'⟩
    exact next s k u last' mark'

theorem PhysicalPath.hit (path : PhysicalPath r e P Y x T W) (hr : r ∈ Obstruction.rows) :
    EarlyHit r.b e P Y T W x := by
  obtain ⟨_, _, passage, capture⟩ := path
  exact capture (Classical.byContradiction (Obstruction.row_entrance hr passage))

/-- Input for one row. Both paths must use the same height and boundary.
The direct and the selected-height arguments can supply different placements. -/
def RowSuccess (r : Obstruction.Row) (e : Nat) : Prop :=
  ∀ x y, RowPair r e x y → ∃ h Y z T W : Nat,
    r.b * r.b ^ (h+h) ≤ Y ∧
    (∀ v, v = x ∨ v = y → EarlyHit r.b e (r.b ^ h) Y T W v →
      ∃ t, term r.b e v t = z) ∧
    PhysicalPath r e (r.b ^ h) Y x T W ∧ PhysicalPath r e (r.b ^ h) Y y T W

theorem RowSuccess.meet (S : RowSuccess r e) (hr : r ∈ Obstruction.rows)
    (pair : RowPair r e x y) : Meet r.b e x y := by
  obtain ⟨h,Y,z,T,W,_,merge,left,right⟩ := S x y pair
  obtain ⟨i, hi⟩ := merge x (.inl rfl) (left.hit hr)
  obtain ⟨j, hj⟩ := merge y (.inr rfl) (right.hit hr)
  exact ⟨i,j,hi.trans hj.symm⟩

/-- Use the unconditional bridge whenever the estimates work at every
sufficiently high placement on a fixed progression. -/
theorem RowSuccess.of_progression {α m : Nat} (hb : 3 ≤ r.b)
    (hD : r.b-1 = 2^α*m) (hm : m%2 = 1)
    (estimates : ∀ x y, RowPair r e x y →
      ∃ (A : Int) (T W u h0 : Nat), 0 < u ∧
      ∀ d0 : Nat, e < d0 → ∃ H0 : Nat, ∀ h Y : Nat,
        H0 < h → h%u = h0%u → r.b*r.b^(h+h) ≤ Y → BridgeBoundary r.b e d0 h Y A →
        PhysicalPath r e (r.b^h) Y x T W ∧ PhysicalPath r e (r.b^h) Y y T W) :
    RowSuccess r e := by
  intro x y pair
  obtain ⟨A,T,W,u,h0,hu,paths⟩ := estimates x y pair
  obtain ⟨d0,after,place⟩ := early_rectangle hb e (y+e) T W A hD hm hu h0
  obtain ⟨H0,late⟩ := paths d0 after
  obtain ⟨h,Y,z,hh,hmod,hY,B,_,_,_,merge⟩ := place H0
  exact ⟨h,Y,Y+z,T,W,hY,fun v mem => merge v (by
    rcases mem with rfl | rfl
    · have hd : m ∣ r.b-1 := hD ▸ Nat.dvd_mul_left _ _
      apply SameCycle.of_mod
      rw [← Nat.mod_mod_of_dvd _ hd, pair.equal, Nat.mod_mod_of_dvd _ hd]
    · exact SameCycle.refl _ _), late h Y hh hmod hY B⟩

/-- Eight actual iterations supply a multiple of gcd(b-1,256). Negating a
nonzero such residue preserves this divisibility and puts it in a checked row. -/
theorem row_after_eight (hb : 11 ≤ b) (hub : b ≤ 256)
    (hne : (term b e x 8 + e) % (b - 1) ≠ 0) :
    ∃ r ∈ Obstruction.rows, r.b = b ∧
      ∃ k < r.ell, (2 ^ k * r.x + (term b e x 8 + e)) % (b - 1) = 0 := by
  let D := b - 1
  let u := term b e x 8 + e
  have hlt : u % D < D := Nat.mod_lt _ (by unfold D; omega)
  have hpos : 0 < u % D := Nat.pos_of_ne_zero hne
  have hd : Nat.gcd D 256 ∣ u % D := by
    unfold u D
    rw [shifted (by omega : 2 ≤ b)]
    apply (Nat.dvd_mod_iff (Nat.gcd_dvd_left (b - 1) 256)).mpr
    exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right (b - 1) 256) (x + e)
  have hneg := Nat.dvd_sub (Nat.gcd_dvd_left D 256) hd
  obtain ⟨r, hr, heq, k, hk, hphase⟩ := Obstruction.rows_cover hb hub
    (by omega : 0 < D - u % D) (by change D - u % D < D; omega) hneg
  refine ⟨r, hr, heq, k, hk, ?_⟩
  change (2 ^ k * r.x + u) % D = 0
  rw [Nat.add_mod, hphase, Nat.sub_add_cancel (Nat.le_of_lt hlt), Nat.mod_self]

/-- Equal shifted residues remain equal through stabilization. A zero result
uses the independent aligned theorem, so it needs no physical row hypothesis. -/
theorem equal_of_rows (hb : 11 ≤ b) (hub : b ≤ 256)
    (paths : ∀ r ∈ Obstruction.rows, r.b = b → RowSuccess r e) : EqualResidue b e := by
  intro x y hx hy heq _
  have hb2 : 2 ≤ b := by omega
  have h8 : (term b e x 8 + e) % (b - 1) = (term b e y 8 + e) % (b - 1) := by
    rw [shifted hb2, shifted hb2, ← Nat.mul_mod_mod, heq, Nat.mul_mod_mod]
  have hpx := permittedTerm hx b 8
  have hpy := permittedTerm hy b 8
  apply Meet.lift (i := 8) (j := 8)
  by_cases hz : (term b e x 8 + e) % (b - 1) = 0
  · exact aligned b hb2 e _ _ hpx hpy (Nat.dvd_of_mod_eq_zero hz)
      (Nat.dvd_of_mod_eq_zero (h8.symm.trans hz))
  obtain ⟨r, hr, rfl, hphase⟩ := row_after_eight hb hub hz
  exact (paths r hr rfl).meet hr ⟨hpx, hpy, h8, hz, hphase⟩

end FiniteEntrance

/-- Conditional classification for 11 through 256. The arithmetic reduction
works for any displayed factorization, including the usual odd part m.
The hypotheses about physical paths remain to be proved row by row. -/
theorem finite_exact_cycles {b m α e : Nat} (hb : 11 ≤ b) (hub : b ≤ 256)
    (factor : b - 1 = 2 ^ α * m)
    (paths : ∀ r ∈ Obstruction.rows, r.b = b → FiniteEntrance.RowSuccess r e) :
    ExactCycles b m e :=
  (equalResidue_iff (by omega : 2 ≤ b) factor).mpr (FiniteEntrance.equal_of_rows hb hub paths)

/-- The directed formulation in FiniteEntrance, with the same open input. -/
theorem finite_meet_iff {b m α e : Nat} (hb : 11 ≤ b) (hub : b ≤ 256)
    (factor : b - 1 = 2 ^ α * m) (odd : m % 2 = 1)
    (paths : ∀ r ∈ Obstruction.rows, r.b = b → FiniteEntrance.RowSuccess r e)
    (x y : Nat) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ k : Nat, (x + e) % m = (2 ^ k * (y + e)) % m :=
  (finite_exact_cycles hb hub factor paths x y hx hy).trans
    (by
      constructor
      · intro h
        obtain ⟨k,_,_,eq⟩ := h.symm.power odd
        exact ⟨k,eq.symm⟩
      · rintro ⟨k,eq⟩
        exact (SameCycle.of_power eq.symm).symm)

end Classification.General
