import Classification.General.MassGrid

/-!
FiniteEntrance §2, subdivided case. Times and position bounds are integers
in units of b^(-8). Each cut includes the weight used on the interval ending
there. The checker reconstructs all four cumulative masses for every cut.
-/

namespace Classification.General.Mass

structure Cut where
  time : Nat
  pos : Nat
  z : Weight

def initial (r : Request) := r.w * r.b^7
def deadline (r : Request) := r.v * r.b^7

/-- Numerator and denominator of z^(-u) max(1,L_z z^p). -/
def factorN (r : Request) (z : Weight) :=
  z.q^r.u * max (priceD r z r.p) (priceN r z r.p)

def factorD (r : Request) (z : Weight) := z.n^r.u * priceD r z r.p

/-- Compare the two sides of (4) after transferring all subtractions.
    For example, (4) reads balance(s',x) ≤ balance(s,x'). -/
def balance (r : Request) (z : Weight) (d s x : Nat) :=
  factorD r z * cumulative z r.b d x + factorN r z * cumulative z r.b d s

def stepCheck (r : Request) (s x : Nat) (c : Cut) : Bool :=
  let z := c.z
  decide z.Valid &&
    decide (priceD r z r.h ≤ priceN r z r.h) &&
    decide (priceN r z (r.ceiling-r.p) < priceD r z (r.ceiling-r.p)) &&
    decide (s < c.time ∧ c.time ≤ deadline r ∧ x ≤ c.pos ∧ c.pos < r.b^8) &&
    decide (balance r z 8 c.time x ≤ balance r z 8 s c.pos)

def traceCheck (r : Request) : Nat → Nat → List Cut → Bool
  | s, x, [] => decide (s = deadline r ∧ x < r.b^8)
  | s, x, c :: tail => stepCheck r s x c && traceCheck r c.time c.pos tail

def intervalCheck (r : Request) (cs : List Cut) : Bool :=
  decide r.Valid && decide (r.h = 0) && traceCheck r 0 (initial r) cs

structure Step (r : Request) (s x : Nat) (c : Cut) : Prop extends Admissible r c.z where
  later : s < c.time
  time_le : c.time ≤ deadline r
  pos_le : x ≤ c.pos
  inside : c.pos < r.b^8
  cover : balance r c.z 8 c.time x ≤ balance r c.z 8 s c.pos

inductive Trace (r : Request) : Nat → Nat → List Cut → Prop
  | done {s x} : s = deadline r → x < r.b^8 → Trace r s x []
  | more {s x c tail} : Step r s x c → Trace r c.time c.pos tail → Trace r s x (c :: tail)

structure Subdivision (r : Request) (cs : List Cut) : Prop where
  shape : r.Valid
  zero : r.h = 0
  path : Trace r 0 (initial r) cs

variable {r : Request} {z : Weight} {s x k : Nat} {c : Cut} {cs : List Cut}

theorem Request.Valid.base (hr : r.Valid) : 0 < r.b := Nat.lt_of_lt_of_le (by decide) hr.1

theorem Request.Valid.short (hr : r.Valid) : deadline r < r.b^8 := by
  rw [deadline, Nat.pow_succ' (n := 7)]
  exact Nat.mul_lt_mul_of_pos_right hr.2.2.2.2.2.1 (Nat.pow_pos hr.base)

theorem factorD_pos (r : Request) (hz : z.Valid) : 0 < factorD r z :=
  Nat.mul_pos (Nat.pow_pos hz.1) (priceD_pos hz _ _)

theorem factorN_pos (r : Request) (hz : z.Valid) : 0 < factorN r z :=
  Nat.mul_pos (Nat.pow_pos hz.qpos) (Nat.lt_of_lt_of_le
    (priceD_pos hz _ _) (Nat.le_max_left _ _))

theorem step_sound (hr : r.Valid) (ok : stepCheck r s x c = true) : Step r s x c := by
  simp only [stepCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hz, low⟩, high⟩, later, time_le, pos_le, inside⟩, cover⟩ := ok
  exact ⟨⟨hr, hz, low, Nat.le_of_lt high⟩, later, time_le, pos_le, inside, cover⟩

theorem trace_sound (hr : r.Valid) (ok : traceCheck r s x cs = true) : Trace r s x cs := by
  induction cs generalizing s x with
  | nil =>
    rw [traceCheck, decide_eq_true_eq] at ok
    exact .done ok.1 ok.2
  | cons c tail ih =>
    rw [traceCheck, Bool.and_eq_true] at ok
    exact .more (step_sound hr ok.1) (ih ok.2)

theorem interval_sound (ok : intervalCheck r cs = true) : Subdivision r cs := by
  simp only [intervalCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1, ok.1.2, trace_sound ok.1.1 ok.2⟩

/-- At the indicated cuts the literal differences in (4) are nonnegative,
    so they can also be taken as natural-number subtractions. -/
theorem Step.increments (h : Step r s x c) :
    factorN r c.z * (cumulative c.z r.b 8 c.time - cumulative c.z r.b 8 s) ≤
    factorD r c.z * (cumulative c.z r.b 8 c.pos - cumulative c.z r.b 8 x) := by
  have hx := Nat.mul_le_mul_left (factorD r c.z)
    (cumulative_mono h.weight h.shape.base h.pos_le (Nat.le_of_lt h.inside))
  have ht := Nat.mul_le_mul_left (factorN r c.z)
    (cumulative_mono h.weight h.shape.base (Nat.le_of_lt h.later)
      (Nat.le_trans h.time_le (Nat.le_of_lt h.shape.short)))
  have hc := h.cover
  unfold balance at hc
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
  omega

theorem balance_refine (hr : r.Valid) (z : Weight) (hs : s ≤ r.b^8) (hx : x ≤ r.b^8)
    (k : Nat) : balance r z (8+k) (s*r.b^k) (x*r.b^k) =
      balance r z 8 s x * (geom z r.b)^k := by
  rw [balance, balance, cumulative_refine z hr.base hx, cumulative_refine z hr.base hs,
    Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]

/-- f records positions at the original time cuts, in units of b^(-(8+k)).
    The premise is the upper bound on mass increments, on that finer mesh. -/
def Budget (r : Request) (k : Nat) (f : Nat → Nat) (s : Nat) (c : Cut) : Prop :=
  balance r c.z (8+k) (s*r.b^k) (f c.time) ≤
    balance r c.z (8+k) (c.time*r.b^k) (f s)

def Follows (r : Request) (k : Nat) (f : Nat → Nat) : Nat → List Cut → Prop
  | _, [] => True
  | s, c :: tail => Budget r k f s c ∧ Follows r k f c.time tail

variable {f : Nat → Nat}

theorem Step.advance (h : Step r s x c) (init : f s ≤ x*r.b^k)
    (budget : Budget r k f s c) (bound : f c.time ≤ r.b^(8+k)) :
    f c.time ≤ c.pos*r.b^k := by
  have hr := h.shape
  have ht := Nat.le_trans h.time_le (Nat.le_of_lt hr.short)
  have hs := Nat.le_trans (Nat.le_of_lt h.later) ht
  have hx := Nat.le_trans h.pos_le (Nat.le_of_lt h.inside)
  have hxk : x*r.b^k ≤ r.b^(8+k) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ hx
  have cover := Nat.mul_le_mul_right ((geom c.z r.b)^k) h.cover
  rw [← balance_refine hr _ ht hx, ← balance_refine hr _ hs (Nat.le_of_lt h.inside)] at cover
  have low := Nat.mul_le_mul_left (factorD r c.z)
    (cumulative_mono h.weight hr.base init hxk)
  unfold Budget balance at budget
  unfold balance at cover
  apply Nat.le_of_not_gt
  intro bad
  have high := Nat.mul_lt_mul_of_pos_left
    (cumulative_strict h.weight hr.base bad bound) (factorD_pos r h.weight)
  omega

theorem Trace.no_hit (h : Trace r s x cs) (hr : r.Valid)
    (init : f s ≤ x*r.b^k) (budget : Follows r k f s cs)
    (bound : ∀ t ≤ deadline r, f t ≤ r.b^(8+k)) : f (deadline r) < r.b^(8+k) := by
  induction h with
  | done eq lt =>
    rw [eq] at init
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt init (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos hr.base))
  | more step _ ih =>
    rw [Follows] at budget
    exact ih (step.advance init budget.1 (bound _ step.time_le)) budget.2

/-- Conditional exclusion on every refined finite grid. The analytic
    passage from record limits to a mass budget is a separate hypothesis. -/
theorem interval_no_hit (ok : intervalCheck r cs = true) (init : f 0 ≤ initial r*r.b^k)
    (budget : Follows r k f 0 cs) (bound : ∀ t ≤ deadline r, f t ≤ r.b^(8+k)) :
    f (deadline r) < r.b^(8+k) :=
  (interval_sound ok).path.no_hit (interval_sound ok).shape init budget bound

/-- In the scalar branch j = a−d can be positive. Time uses the original
    cuts, and position uses the same refinement as in the subdivision. -/
def ScalarBudget (r : Request) (z : Weight) (j k : Nat) (f : Nat → Nat) : Prop :=
  z.n^(r.u-j) * cumulative z r.b (8+k) (f (deadline r)) ≤
    z.n^(r.u-j) * cumulative z r.b (8+k) (f 0) +
    z.q^(r.u-j) * cumulative z r.b (8+k) (deadline r*r.b^k)

theorem Scalar.no_hit (h : Scalar r z) {j : Nat} (hj : j ≤ r.h)
    (init : f 0 ≤ (j+r.w)*r.b^7*r.b^k) (budget : ScalarBudget r z j k f)
    (bound : f (deadline r) ≤ r.b^(8+k)) : f (deadline r) < r.b^(8+k) := by
  have hb := h.shape.base
  have hwidth := h.shape.2.2.2.2.2.2.1
  have pos : (j+r.w)*r.b^7*r.b^k ≤ r.b^(8+k) := by
    rw [Nat.pow_add, Nat.pow_succ' (n := 7)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have lo := Nat.mul_le_mul_left (z.n^(r.u-j)) (cumulative_mono h.weight hb init pos)
  have strict := h.refined_gap hj (7+k)
  rw [show 1+(7+k) = 8+k by omega, Nat.pow_add r.b 7 k,
    ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_sub_left_distrib] at strict
  unfold ScalarBudget at budget
  change _ ≤ _ + _ * cumulative z r.b (8+k) (r.v*r.b^7*r.b^k) at budget
  apply Nat.lt_of_le_of_ne bound
  intro eq
  rw [eq] at budget
  omega

/-- Conditional consequence of either kind of finite certificate. The
    caller supplies the applicable upper bound on record increments. -/
theorem certified_no_hit (cert : (∃ z, Scalar r z) ∨ (∃ cuts, Subdivision r cuts))
    {j : Nat} (hj : j ≤ r.h) (init : f 0 ≤ (j+r.w)*r.b^7*r.b^k)
    (bound : ∀ t ≤ deadline r, f t ≤ r.b^(8+k))
    (single : ∀ z, Scalar r z → ScalarBudget r z j k f)
    (many : ∀ cuts, Subdivision r cuts → Follows r k f 0 cuts) :
    f (deadline r) < r.b^(8+k) := by
  rcases cert with ⟨z, h⟩ | ⟨cuts, h⟩
  · exact h.no_hit hj init (single z h) (bound _ (Nat.le_refl _))
  · have hz := h.zero
    rw [show j = 0 by omega, Nat.zero_add] at init
    exact h.path.no_hit h.shape init (many cuts h) bound

structure IntervalCase where
  req : Request
  cuts : List Cut

def IntervalCase.check (i : IntervalCase) := intervalCheck i.req i.cuts

end Classification.General.Mass
