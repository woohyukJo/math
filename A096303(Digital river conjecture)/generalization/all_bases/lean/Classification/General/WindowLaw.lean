import Classification.General.WindowGrowth

/-!
Recover mass proportionality at every interior terminating level.
The two neighboring time cuts bracket the record rise. Their input
mass difference tends uniformly to zero, even for a singular weight.
-/
namespace Classification.General.RecordWindow

open Mass ExtremalCell TerminatingLimit ClockApprox LevelPair

variable {b M P Q D V t n i m j d p : Nat} {A : Int} {z : Weight}
  (R : RecordWindow b A z M P Q D V t)

abbrev spatialMass := AlignedPrice.increment z b R.H R.u R.k
def levelMassAt (n i : Nat) :=
  cumulative z b R.H (R.point n i) - R.value R.start
def atCut (m j : Nat) := R.value (R.timeCut m j) - R.value R.start

/-- Replace a point by two adjacent cuts. Cost from the record error
and cost from the time error are measured in their respective masses. -/
private theorem squeeze {X Y G E f v l u s t : Nat} (left : l ≤ f) (right : f ≤ u)
    (lo : E * dist (G*l) (Y*s) ≤ X*G) (hi : E * dist (G*u) (Y*t) ≤ X*G)
    (ls : E*(v-s) ≤ G) (ht : E*(t-v) ≤ G) :
    E*dist (G*f) (Y*v) ≤ (X+Y)*G := by
  have a := Nat.mul_le_mul_left (E*G) left
  have c := Nat.mul_le_mul_left (E*G) right
  have lsub := Nat.mul_le_mul_left Y ls
  have hsub := Nat.mul_le_mul_left Y ht
  rw [Nat.mul_left_comm, Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at lsub hsub
  unfold dist at lo hi ⊢
  simp only [Nat.mul_add,Nat.mul_sub_left_distrib,Nat.mul_assoc] at lo hi
  simp only [Nat.mul_assoc] at a c
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
  omega

theorem cut_error {E : Nat} (le : E ≤ t+1) (hm : m ≤ t) (hj : j ≤ b^m) :
    E * dist ((geom z b)^m * R.atCut m j) (R.gain * cumulative z b m j) ≤ R.mass*(geom z b)^m := by
  have h := R.flat.linear R.inside R.depth R.weight rfl hm (Nat.zero_le j) hj
  rw [Linear,cut_zero, span,span,cumulative_zero,Nat.sub_zero] at h
  apply Nat.le_trans (Nat.mul_le_mul_right _ le)
  rw [Nat.mul_comm, ← dist_mul, dist_eq_abs]
  rw [Nat.mul_comm _ (t+1), Nat.mul_comm _ (t+1), ← Nat.mul_assoc, ← Nat.mul_assoc (t+1) R.gain]
  exact h

/-- Convert location of the last passage clock to a lower and an
upper record bound at adjacent cuts on a common time mesh. -/
theorem cut_bracket (hn : n ≤ R.k) (hi : i < b^n) (hm : m < R.h) (hj : j ≤ b^m)
    (close : dist (R.passage n i) (j*b^(R.h-m)) ≤ b^(R.h-(m+1))) :
    R.atCut m (j-1) ≤ R.levelMassAt n i ∧
      R.levelMassAt n i ≤ R.atCut m (min (j+1) (b^m)) := by
  have pos : 0 < b := by have := R.base; omega
  have hsmall : b^(R.h-(m+1)) < b^(R.h-m) := (Nat.pow_lt_pow_iff_right R.base2).mpr (by omega)
  have br := R.bracket hi hn
  obtain ⟨p,q⟩ := dist_le_iff.mp close
  have low : (j-1)*b^(R.h-m) ≤ R.passage n i := by
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have left := R.hit.record_mono (Nat.add_le_add_left low R.start)
  have right : R.point n i ≤ R.f (R.timeCut m (min (j+1) (b^m))) := by
    by_cases less : j < b^m
    · rw [Nat.min_eq_left less]
      have end' := Nat.mul_le_mul_right (b^(R.h-m)) less
      rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hm)] at end'
      exact Nat.le_of_lt (br.after _ (by rw [Nat.succ_mul]; omega) end')
    · rw [Nat.min_eq_right (by omega)]
      rw [timeCut,← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hm)]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (R.inside_point hi hn).2 R.stop_le)
  exact ⟨Nat.sub_le_sub_right (cumulative_mono R.weight pos (Nat.le_trans left br.below)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (R.inside_point hi hn).2 R.full))) _,
    Nat.sub_le_sub_right (cumulative_mono R.weight pos right (R.hit.record_bound _)) _⟩

/-- An arbitrary target precision controls the two input errors at
once, uniformly over the original height of the record. -/
theorem point_error {E : Nat} (hn : n ≤ R.k) (hi : i < b^n) (hm : m < t)
    (hj : j ≤ b^m) (enough : E ≤ t+1)
    (fine : ∀ a c : Nat, a ≤ c → c ≤ b^m → c-a ≤ 1 →
      E*(cumulative z b m c - cumulative z b m a) ≤ (geom z b)^m)
    (close : dist (R.passage n i) (j*b^(R.h-m)) ≤ b^(R.h-(m+1))) :
    E * dist ((geom z b)^m * R.levelMassAt n i) (R.gain * cumulative z b m j) ≤
      (R.mass+R.gain)*(geom z b)^m := by
  have pair := R.cut_bracket hn hi (Nat.lt_of_lt_of_le hm R.depth) hj close
  exact squeeze pair.1 pair.2
    (R.cut_error enough (Nat.le_of_lt hm) (by omega : j-1 ≤ b^m))
    (R.cut_error enough (Nat.le_of_lt hm) (Nat.min_le_right _ (b^m)))
    (fine _ _ (by omega) hj (by omega)) (fine _ _ (by omega) (by omega) (by omega))

theorem mass_share : R.mass+R.gain ≤ (M+1)*V*R.spatialMass := by
  have here : R.mass ≤ V*R.spatialMass := R.focus.core.body
  have bound : R.gain ≤ M*R.mass := R.cap
  rw [Nat.mul_assoc,Nat.succ_mul]
  have := Nat.mul_le_mul_left M here
  omega

theorem point_at_limit_scale {E : Nat} (hn : n ≤ R.k) (hi : i < b^n)
    (hm : m < t) (hd : d ≤ m) (hp : p ≤ b^d)
    (hE : E*(M+1)*V*(geom z b)^d ≤ t+1)
    (fine : ∀ a c : Nat, a ≤ c → c ≤ b^m → c-a ≤ 1 →
      E*(M+1)*V*(geom z b)^d*(cumulative z b m c-cumulative z b m a) ≤ (geom z b)^m)
    (close : dist (R.passage n i) (p*b^(R.h-d)) ≤ b^(R.h-(m+1))) :
    E*dist ((geom z b)^d*R.levelMassAt n i) (R.gain*cumulative z b d p) ≤ R.spatialMass := by
  have pos : 0 < (geom z b)^m := Nat.pow_pos (geom_pos R.weight (by have := R.base; omega))
  have cap := R.mass_share
  have hv : 0 < V := Nat.pos_of_mul_pos_right
    (Nat.lt_of_lt_of_le R.inc_pos R.focus.core.body)
  have he := R.point_error hn hi hm (lift_le hd hp) hE fine (by
    rw [lift, Nat.mul_assoc,← Nat.pow_add, show m-d+(R.h-m)=R.h-d by have := R.depth; omega]
    exact close)
  rw [cumulative_lift R.base2 z hd hp, ← Nat.mul_assoc R.gain] at he
  have eq : (geom z b)^m*R.levelMassAt n i =
      (geom z b)^d*R.levelMassAt n i*(geom z b)^(m-d) := by
    rw [Nat.mul_right_comm,← Nat.pow_add, Nat.add_sub_of_le hd]
  rw [eq, dist_mul] at he
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos
    (Nat.mul_pos (show 0 < M+1 by omega) hv) pos)
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.le_trans he (Nat.mul_le_mul_right _ cap)) (Nat.le_of_eq ?_))
  · rw [Nat.mul_assoc E _ V, Nat.mul_assoc _ ((geom z b)^d)]
    rw [Nat.mul_left_comm ((geom z b)^d), ← Nat.pow_add,Nat.add_sub_of_le hd]
    ac_rfl
  · ac_rfl

/-- The limiting clock is a terminating rational. Its fixed mass can
replace the corresponding record increment with vanishing error. -/
theorem law_at_level {σ : Nat → Nat} (seq : Increasing σ)
    (W : ∀ t, RecordWindow b A z M P Q D V (σ t))
    (hi : i < b^n) (hp : p ≤ b^d)
    (limit : Converges b (fun t => (W t).h) (fun t => (W t).passage n i) d p) :
    GridContinuity.Vanishing (fun t => (W t).spatialMass)
      (fun t => (geom z b)^d * (W t).levelMassAt n i)
      (fun t => (W t).gain * cumulative z b d p) := by
  intro E
  let I := E*(M+1)*V*(geom z b)^d
  have hb := (W 0).base2
  obtain ⟨a,sharp⟩ := GridContinuity.forward hb (W 0).weight I
  let m := d+a
  obtain ⟨N,close⟩ := limit (m+1)
  refine ⟨N+I+m+n+1,?_⟩
  intro t ht
  have ht' := seq.index t
  have ht'' := (W t).focus.depth
  have hm : d ≤ m := Nat.le_add_right _ _
  apply (W t).point_at_limit_scale (m:=m) (by omega : n ≤ (W t).k)
    hi (by omega) hm hp (by change I ≤ _; omega) _ (close t (by omega))
  intro u v order last h
  exact sharp m (by unfold m; omega) u v order last
    (Nat.le_trans h (Nat.pow_pos (by omega)))

end Classification.General.RecordWindow
