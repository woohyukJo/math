import Classification.General.RecordWindow
import Classification.General.LevelPair

/-! An interior terminating output level has a last-passage clock with
bounded digit cost in the limit. Neither a real-valued limit function
nor a differentiability theorem is assumed here. -/

namespace Classification.General.RecordWindow

open Mass ExtremalCell TerminatingLimit ClockApprox

variable {b P Q M D V t d j : Nat} {A : Int} {z : Weight}
  (R : RecordWindow b A z M P Q D V t)

def timeCut (d j : Nat) := R.start+j*b^(R.h-d)

theorem mass_of_child (hd : d ≤ t) (margin : 2*((geom z b)^d*Q) ≤ t+1) (hj : j < b^d) :
    R.mass ≤ ((geom z b)^d*(2*Q)) *
      (R.value (R.timeCut d (j+1)) - R.value (R.timeCut d j)) := by
  have lower := R.flat.expansion R.inside (child_bound R.weight rfl) R.depth
    hd R.high R.positive (Nat.succ_pos _) margin hj
  rw [Y, ← cut_succ] at lower
  exact lower

/-- If a child at a fixed resolution is contained in the spatial cell,
it must traverse at least a fixed fraction of that cell. -/
theorem movement (hb : 3 ≤ b) (hz : z.Valid) (M P Q D V : Nat) (A : Int) (d : Nat) :
    ∃ m N, ∀ t ≥ N, ∀ R : RecordWindow b A z M P Q D V t, m ≤ R.k ∧
      ∀ j, j < b^d → R.u ≤ R.f (R.timeCut d j) →
        R.f (R.timeCut d (j+1)) ≤ R.u + b^R.k →
        b^(R.k-m) < R.f (R.timeCut d (j+1))-R.f (R.timeCut d j) := by
  let L := (geom z b)^d * (2*Q)
  obtain ⟨m,small⟩ := short_inside (by omega : 2 ≤ b) hz (M*L+1)
  refine ⟨m,m+d+2*((geom z b)^d*Q),?_⟩
  intro t ht r
  have deep := r.focus.depth
  refine ⟨by omega,?_⟩
  intro j hj start finish
  have lower := r.mass_of_child (by omega : d ≤ t) (by omega) hj
  let a := r.timeCut d j
  let c := r.timeCut d (j+1)
  let dy := r.value c-r.value a
  have pos : 0 < dy := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le r.inc_pos lower)
  have mono : r.f a ≤ r.f c := r.hit.record_mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ j)) _)
  apply Nat.lt_of_not_ge
  intro short
  have step : (M*L+1)*dy ≤ AlignedPrice.increment z b r.H r.u r.k :=
    small r.focus.core.fits.aligned r.full (by omega) start mono finish short
  have pay : M*r.mass ≤ M*(L*dy) := Nat.mul_le_mul_left _ lower
  rw [Nat.succ_mul,Nat.mul_assoc] at step
  have := r.mass_le
  omega

/-- A last passage cannot be followed by a full child cell ending
within C² jump floors of that level. This holds for all interior
terminating levels of a fixed resolution at the same threshold. -/
theorem eventual_growth (hb : 3 ≤ b) (hz : z.Valid) (M P Q D V C : Nat)
    (A : Int) (d l : Nat) :
    ∃ N, ∀ t ≥ N, ∀ R : RecordWindow b A z M P Q D V t,
      ∀ Y₀ r, R.u ≤ Y₀ → Y₀+b^(R.k-l) ≤ R.u+b^R.k →
      Bracket R.f R.start (b^R.h) Y₀ r →
      Growth b R.i R.h d Y₀ r C (crossingFloor b R.H A) R.f := by
  obtain ⟨m,N,large⟩ := movement hb hz M P Q D V A d
  refine ⟨N+d+l+C*C*b^m+C*C*b^l,?_⟩
  intro t ht R Y₀ r left right bracket
  obtain ⟨enough,rise⟩ := large t (by omega) R
  have depth := R.focus.depth
  let F := crossingFloor b R.H A
  have fine (v : Nat) (ok : v ≤ R.k) (bound : C*C*b^v ≤ t+1) : C*C*F < b^(R.k-v) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b^v)
    rw [← Nat.pow_add, Nat.sub_add_cancel ok, Nat.mul_right_comm]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul bound (Nat.le_succ F)) R.focus.jump
  have small := fine l (by omega) (by omega)
  have tiny := fine m enough (by omega)
  intro j hj later _
  have top : j*b^(R.h-d) ≤ b^R.h := by
    have a := Nat.mul_le_mul_right (b^(R.h-d)) (Nat.le_of_lt hj)
    rwa [← Nat.pow_add, Nat.add_sub_of_le (by have := R.depth; omega : d ≤ R.h)] at a
  have after : Y₀ < R.f (R.timeCut d j) := bracket.after _ later top
  change Y₀+C*C*F < R.f (R.timeCut d (j+1))
  apply Nat.lt_of_not_ge
  intro short
  have := rise j hj (by omega) (by omega)
  omega

def point (l a : Nat) := R.u + a*b^(R.k-l)

def passage (l a : Nat) := lastClock R.f R.start (b^R.h) (R.point l a)

theorem inside_point {l a : Nat} (ha : a < b^l) (deep : l ≤ R.k) :
    R.u ≤ R.point l a ∧ R.point l a + b^(R.k-l) ≤ R.u + b^R.k := by
  have bound := Nat.mul_le_mul_right (b^(R.k-l)) ha
  rw [Nat.succ_mul,← Nat.pow_add, Nat.add_sub_of_le deep] at bound
  exact ⟨Nat.le_add_right _ _,by unfold point; omega⟩

theorem bracket {l a : Nat} (ha : a < b^l) (deep : l ≤ R.k) :
    Bracket R.f R.start (b^R.h) (R.point l a) (R.passage l a) := by
  obtain ⟨early,late⟩ := R.inside_point ha deep
  have positive : 0 < b^(R.k-l) := Nat.pow_pos (by have := R.base; omega)
  have last := R.stop_le
  exact lastClock_spec (Nat.le_trans R.start_le early) (by omega)

theorem point_coefficient {l a : Nat} (ha : a < b^l) (deep : l ≤ R.k) :
    cellCoefficient b R.i (R.point l a) A = cellCoefficient b R.i R.u A + digits b a := by
  have div : b^R.k ∣ R.u := R.focus.core.fits.aligned
  have size := Nat.mul_lt_mul_of_pos_right ha
    (Nat.pow_pos (n:=R.k-l) (by have := R.base; omega : 0 < b))
  rw [← Nat.pow_add, Nat.add_sub_of_le deep] at size
  rw [cellCoefficient, point, Rigidity.no_carry R.base2 div size,
    digits_shift R.base2,cellCoefficient]
  omega

/-- One increasing subsequence for every terminating interior spatial
level. Its inverse times terminate and their digit excess is uniformly
bounded, independently of the level denominator. -/
theorem inverse (hb : 3 ≤ b) (hz : z.Valid)
    (S : ∀ t, RecordWindow b A z M P Q D V t) :
    ∃ C σ d p, Increasing σ ∧ LevelPair.Inverse b C d p ∧
      ∀ n i, LevelPair.Interior b n i → Converges b
        (fun t => (S (σ t)).h) (fun t => (S (σ t)).passage n i) (d n i) (p n i) := by
  obtain ⟨cut,C,G,L⟩ := level_bounds hb (by decide : 0 < 1)
  let B := D+cut.natAbs+1
  have deep : Deep (fun t => (S t).h) := fun d => ⟨d,fun t h => Nat.le_trans h (S t).depth⟩
  refine ⟨B,?_⟩
  refine LevelPair.extract_inverse (by omega : 2 ≤ b) (error:=fun _ _ => 1)
    (clock:=fun n i t => (S t).passage n i) deep ?_
  intro n i valid
  apply ClockApprox.approx L deep
  intro d
  obtain ⟨N,grow⟩ := eventual_growth hb hz M P Q D V C A d n
  refine ⟨N+n,?_⟩
  intro t ht
  let W := S t
  have hn : n ≤ W.k := Nat.le_trans (by omega : n ≤ t) W.focus.depth
  have inside := W.inside_point valid.2 hn
  have br := W.bracket valid.2 hn
  have coeff := W.focus.core.coeff
  refine ⟨W.i,W.H,W.lo,W.hi,W.τ,W.w,W.point n i,A,W.x,W.hit,br,?_,
    grow t (by omega) W _ _ inside.1 inside.2 br⟩
  rw [W.point_coefficient valid.2 hn]
  unfold B
  omega

end Classification.General.RecordWindow
