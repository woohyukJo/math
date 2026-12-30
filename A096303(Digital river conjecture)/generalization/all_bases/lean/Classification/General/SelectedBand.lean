import Classification.General.SelectedLine
import Classification.General.InverseLine
import Classification.General.InverseBand
import Classification.General.LinePortion

/-!
Transfer the terminating affine inverse to narrow bands of the physical
record. The second subcell adds one unit to both prefix sums, so the
price and comparison coefficient are unchanged.
-/
namespace Classification.General.SelectedLine

open Mass TerminatingLimit LevelPair LinePortion

variable {b P Q M D V : Nat} {A : Int} {z : Weight}
  {W : ∀ t, RecordWindow b A z M P Q D V t}
  (L : SelectedLine b A z P Q M D V W)

abbrev R (t : Nat) := W (L.index t)
abbrev timeExp (t : Nat) := (L.R t).h - L.k
abbrev spaceExp (t : Nat) := (L.R t).k - L.m
def timeOrigin (t : Nat) := (L.R t).start +
  lift b (L.R t).h (L.d L.n L.i) (L.p L.n L.i)
def spaceOrigin (t : Nat) := (L.R t).point L.n L.i

theorem time_deep : Deep (fun t => (L.R t).h) :=
  fun d => ⟨d,fun t h => Nat.le_trans (Nat.le_trans h (L.increases.index t)) (L.R t).depth⟩

theorem space_deep : Deep (fun t => (L.R t).k) :=
  fun d => ⟨d,fun t h => Nat.le_trans (Nat.le_trans h (L.increases.index t)) (L.R t).focus.depth⟩

theorem time_exp_deep : Deep L.timeExp := by
  intro d
  exact (L.time_deep (L.k+d)).imp fun t ht => by dsimp only at ht; unfold timeExp; omega

theorem space_exp_deep : Deep L.spaceExp := by
  intro d
  exact (L.space_deep (L.m+d)).imp fun t ht => by dsimp only at ht; unfold spaceExp; omega

theorem clocks : InverseLine.Clocks b L.d L.p (fun t => (L.R t).h)
    (fun n i t => (L.R t).passage n i) := L.limits

theorem mesh (a : Nat) :
    Eventually fun t => InverseMesh (L.timeOrigin t) (L.spaceOrigin t)
      (b^(L.timeExp t-a)) (b^(L.spaceExp t-a)) (b^a) (L.R t).f := by
  have hb := (W 0).base2
  refine inverse_mesh_of_limits (b:=b) (depth:=fun t => (L.R t).h)
    (origin:=fun t => (L.R t).start) (width:=fun t => b^(L.R t).h)
    (T:=fun t => b^(L.timeExp t-a)) (L.k+a) ?_ ?_
  · exact ⟨0,fun t _ => by simp [timeExp,Nat.sub_sub]⟩
  intro j hj
  have near := InverseLine.converges hb (W 0).weight L.pos L.inv L.law L.pair
    L.time_deep L.clocks a j hj
  refine ⟨_,_,_,near,?_⟩
  apply ((L.time_deep (L.k+a)).and (L.space_deep (L.m+a))).imp
  rintro t ⟨ht,hs⟩
  dsimp only at ht hs ⊢
  constructor
  · have valid := InverseLine.inside hb L.pair hj
    have br := (L.R t).bracket valid.2 hs
    have eq := InverseLine.lift_index (Nat.le_of_lt L.pair.finer) hs b L.i j
    unfold lift at eq
    rw [RecordWindow.point,eq,← Nat.add_assoc] at br
    rw [spaceExp,Nat.sub_sub]
    exact br
  · have eq := InverseLine.lift_clock L.pair ht j
    rw [timeOrigin,timeExp,Nat.sub_sub,Nat.add_assoc,← eq]
    rfl

theorem bands (J : Nat) :
    Eventually fun t => ∃ E, J*E < b^(L.spaceExp t-1) ∧
      Band (L.timeOrigin t+b^(L.timeExp t-1)) (L.spaceOrigin t+b^(L.spaceExp t-1))
        (b^(L.timeExp t-1)) (b^(L.spaceExp t-1)) E (L.R t).f :=
  eventual_inverse_band (W 0).base L.time_exp_deep L.space_exp_deep
    (fun t _ _ le => (L.R t).hit.record_mono le) (fun _ _ => L.mesh _) J

theorem clock_interior : L.p L.n L.i < b^(L.d L.n L.i) := by
  let e := L.d L.m (next b L.n L.i L.m)
  have hp := L.inv.range _ _ L.pair.inside
  rw [L.pair.step.exact] at hp
  have bound : L.d L.n L.i ≤ e :=
    Nat.le_trans (Nat.le_of_lt L.pair.step.finer) L.pair.step.depth
  have pos : 0 < b := by have := (W 0).base; omega
  apply Nat.lt_of_mul_lt_mul_right (a:=b^(e-L.d L.n L.i))
  rw [← Nat.pow_add, Nat.add_sub_of_le bound]
  have low : 0 < b^(e-L.k) := Nat.pow_pos pos
  unfold e at *
  omega

private theorem origin_info {s t K d p : Nat} (hb : 2 ≤ b) (align : b^s ∣ t)
    (lt : p < b^d) (bound : d ≤ K) (deep : K ≤ s) :
    b^(s-K) ∣ t + lift b s d p ∧
      digits b (t + lift b s d p) = digits b t + digits b p := by
  have small := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (n:=s-d) (by omega : 0 < b))
  rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : d ≤ s)] at small
  unfold lift
  rw [Rigidity.no_carry hb align small, digits_shift hb]
  exact ⟨Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) align)
    (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ (by omega)) _),rfl⟩

/-- Width exponents and prefix cost on the second subcell. -/
theorem second {t : Nat} (bigT : 0 < L.timeExp t) (bigS : 0 < L.spaceExp t) :
    b^(L.timeExp t-1) ∣ L.timeOrigin t + b^(L.timeExp t-1) ∧
    b^(L.spaceExp t-1) ∣ L.spaceOrigin t + b^(L.spaceExp t-1) ∧
    Matched.coefficient b A (L.timeOrigin t+b^(L.timeExp t-1))
      (L.spaceOrigin t+b^(L.spaceExp t-1)) = L.coefficient ∧
    (↑(L.spaceExp t-1 : Nat) : Int) - ↑(L.timeExp t-1 : Nat) = L.exponent := by
  let r := L.R t
  have th : L.k < r.h := Nat.lt_of_sub_pos bigT
  have sh : L.m < r.k := Nat.lt_of_sub_pos bigS
  have hb := r.base2
  obtain ⟨time,ts⟩ := origin_info hb (show b^r.h ∣ r.start from r.inside.aligned)
    L.clock_interior (Nat.le_of_lt L.pair.step.finer) (Nat.le_of_lt th)
  obtain ⟨space,ss⟩ := origin_info hb (show b^r.k ∣ r.u from r.focus.core.fits.aligned)
    L.pair.least.interior.2 (Nat.le_of_lt L.pair.finer) (Nat.le_of_lt sh)
  refine ⟨(second_prefix hb bigT time).1,(second_prefix hb bigS space).1,
    (second_coefficient hb bigT bigS time space A).trans ?_,?_⟩
  · change A + ↑(digits b (r.u+lift b r.k L.n L.i)) -
      ↑(digits b (r.start+lift b r.h (L.d L.n L.i) (L.p L.n L.i))) = _
    rw [ss,ts,RecordWindow.start,digits_shift hb,coefficient,← (L.fixed t).1]
    change _ = (A + ↑(digits b r.u) - ↑(digits b r.i)) + _ - _
    omega
  · have ord := r.order
    rw [exponent, ← (L.fixed t).2]
    change (↑(r.k-L.m-1 : Nat) : Int) - ↑(r.h-L.k-1 : Nat) =
      (L.k : Int)-L.m-↑(r.h-r.k : Nat)
    omega

/-- The jump bound is still negligible after restricting to the little
cell given by the terminating pair and passing to its second subcell. -/
theorem jump (J : Nat) :
    Eventually fun t => J*crossingFloor b (L.R t).H A ≤ b^(L.spaceExp t-1) := by
  apply ((L.space_deep (L.m+1)).and
    (show Eventually (fun t => J*b^(L.m+1) ≤ t) from ⟨_,fun _ h => h⟩)).imp
  rintro t ⟨deep,small⟩
  dsimp only at deep small ⊢
  have r := (L.R t).focus.jump
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=L.m+1) (by have := (W 0).base; omega : 0 < b))
  rw [spaceExp, Nat.sub_sub,← Nat.pow_add, Nat.sub_add_cancel deep,Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans small (Nat.le_succ_of_le (L.increases.index t)))
    (Nat.le_succ _)) (Nat.le_of_lt r)

theorem aligned {allow : Int → Prop} (phase : ∀ t, (W t).Phased allow) :
    AlignedBands b A L.coefficient L.exponent allow := by
  intro J
  obtain ⟨N,good⟩ := ((L.bands J).and ((L.jump J).and
    ((L.time_exp_deep (J+1)).and (L.space_exp_deep (J+1)))))
  obtain ⟨⟨E,err,line⟩,small,tm,sp⟩ := good N (Nat.le_refl _)
  obtain ⟨div,div',same,scale⟩ := L.second (by omega : 0 < L.timeExp N) (by omega)
  obtain ⟨p,ok,mark⟩ := phase (L.index N)
  exact ⟨_,_,_,_,_,E,_,_,_,_,_,p,by exact Nat.le_sub_one_of_lt tm,
    by exact Nat.le_sub_one_of_lt sp,scale,(L.R N).hit,mark,ok,div,div',same,line,err,small⟩

end Classification.General.SelectedLine
