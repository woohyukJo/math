import Classification.General.MassSlackData

/-!
Stability of the finite-grid comparison. The errors are allowed on mass
increments, in the normalized coordinates for the weight in use. They
can have either sign, since the check limits their positive parts.
-/

namespace Classification.General.Mass.Slack

variable {r : Request} {z : Weight} {c : Cut} {cs : List Cut}
  {j k s x : Nat} {f : Nat → Nat}

/-- Positions have denominator b^(8+k). The clock cuts retain denominator b^8. -/
def mass (r : Request) (z : Weight) (k : Nat) (x : Nat) := cumulative z r.b (8+k) x
def total (r : Request) (z : Weight) (k : Nat) := (geom z r.b)^(8+k)
def lift (r : Request) (k x : Nat) := x*r.b^k
def start (r : Request) (j k : Nat) := lift r k ((j+r.w)*r.b^7)

def Entry (r : Request) (z : Weight) (k a b : Nat) :=
  Within (mass r z k a) (mass r z k b) (total r z k)

def Single (r : Request) (z : Weight) (j k : Nat) (f : Nat → Nat) :=
  Within (z.n^(r.u-j) * mass r z k (f (deadline r)))
    (z.n^(r.u-j) * mass r z k (f 0) + z.q^(r.u-j) * mass r z k (lift r k (deadline r)))
    (z.n^(r.u-j) * total r z k)

def Increment (r : Request) (k : Nat) (f : Nat → Nat) (s : Nat) (c : Cut) :=
  Within (balance r c.z (8+k) (lift r k s) (f c.time))
    (balance r c.z (8+k) (lift r k c.time) (f s))
    (factorD r c.z * total r c.z k)

private theorem weighted_entry {a b D u : Nat} (h : Within a b u) :
    scale*(D*a) ≤ D*u + scale*(D*b) := by
  have e := Nat.mul_le_mul_left D h.bound
  rw [Nat.mul_add, Nat.mul_left_comm D scale, Nat.mul_left_comm D scale] at e
  exact e

private theorem scalar_bound {q D a b y top : Nat}
    (gap : Room q (D*(top-b)) (D*top)) (entry : Within a b top)
    (budget : Within (D*y) (D*a+q) (D*top)) : y < top := by
  have he := weighted_entry (D := D) entry
  have hb := budget.bound
  rw [Nat.mul_add] at hb
  unfold Room at gap
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at gap
  apply Nat.lt_of_not_le
  intro bad
  have wrong := Nat.mul_le_mul_left scale (Nat.mul_le_mul_left D bad)
  omega

theorem StrongScalar.no_hit (h : StrongScalar r z) (hj : j ≤ r.h)
    (entry : Entry r z k (f 0) (start r j k)) (budget : Single r z j k f)
    (bound : f (deadline r) ≤ r.b^(8+k)) : f (deadline r) < r.b^(8+k) := by
  have gap := scalar_refine (h.margin j hj) h.valid.shape h.valid.weight hj k
  rw [cumulative_top z h.valid.shape.base] at gap
  have lt := scalar_bound gap entry budget
  apply Nat.lt_of_le_of_ne bound
  intro eq
  change mass r z k (f (deadline r)) < (geom z r.b)^(8+k) at lt
  rw [mass, eq, cumulative_top z h.valid.shape.base] at lt
  exact Nat.lt_irrefl _ lt

theorem step_refine (h : Step r s x c) (room : StepRoom r s x c) (k : Nat) :
    Room (balance r c.z (8+k) (lift r k c.time) (lift r k x))
      (balance r c.z (8+k) (lift r k s) (lift r k c.pos))
      (factorD r c.z * total r c.z k) := by
  have ht := Nat.le_trans h.time_le (Nat.le_of_lt h.shape.short)
  have hs := Nat.le_trans (Nat.le_of_lt h.later) ht
  have hx := Nat.le_trans h.pos_le (Nat.le_of_lt h.inside)
  unfold lift total
  rw [balance_refine h.shape _ ht hx, balance_refine h.shape _ hs (Nat.le_of_lt h.inside),
    Nat.pow_add, ← Nat.mul_assoc (factorD _ _)]
  exact Room.refine room (Nat.pow_pos (geom_pos h.weight h.shape.base))

/-- The strict room at a cut restores the exact upper bound before moving
    to the next weight. Errors do not accumulate along the cut sequence. -/
theorem advance (h : Step r s x c) (room : StepRoom r s x c)
    (entry : Entry r c.z k (f s) (lift r k x)) (budget : Increment r k f s c)
    (bound : f c.time ≤ r.b^(8+k)) : f c.time < lift r k c.pos := by
  have gap := step_refine h room k
  have he := weighted_entry (D := factorD r c.z) entry
  have hb := Within.bound budget
  apply Nat.lt_of_not_le
  intro bad
  have wrong := Nat.mul_le_mul_left scale (Nat.mul_le_mul_left (factorD r c.z)
    (cumulative_mono h.weight h.shape.base bad bound))
  unfold Room balance at gap
  unfold balance at hb
  unfold mass at he
  simp only [Nat.mul_add] at gap hb
  omega

def Steps (r : Request) (k : Nat) (f : Nat → Nat) : Nat → List Cut → Prop
  | _, [] => True
  | s, c :: tail => Increment r k f s c ∧ Steps r k f c.time tail

def First (r : Request) (k : Nat) (f : Nat → Nat) (s x : Nat) : List Cut → Prop
  | [] => f s ≤ lift r k x
  | c :: _ => Entry r c.z k (f s) (lift r k x)

private theorem first_of_le (h : Trace r s x cs) (hx : x < r.b^8)
    (hinit : f s ≤ lift r k x) : First r k f s x cs := by
  cases h with
  | done => exact hinit
  | more step tail =>
    have hbound : lift r k x ≤ r.b^(8+k) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt hx)
    have le := cumulative_mono step.weight step.shape.base hinit hbound
    rw [First, Entry, Within, mass, mass, Nat.sub_eq_zero_of_le le, Nat.mul_zero]
    exact Nat.zero_le _

theorem trace_no_hit (hr : r.Valid) (h : Trace r s x cs)
    (room : traceRoom r s x cs = true) (entry : First r k f s x cs)
    (budget : Steps r k f s cs) (bound : ∀ t ≤ deadline r, f t ≤ r.b^(8+k)) :
    f (deadline r) < r.b^(8+k) := by
  induction h with
  | done eq lt =>
    rw [First, eq] at entry
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt entry (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos hr.base))
  | more step tail ih =>
    rw [traceRoom, Bool.and_eq_true, decide_eq_true_eq] at room
    rw [Steps] at budget
    rw [First] at entry
    have next := advance step room.1 entry budget.1 (bound _ step.time_le)
    exact ih room.2 (first_of_le tail step.inside (Nat.le_of_lt next)) budget.2

theorem StrongSubdivision.no_hit (h : StrongSubdivision r cs)
    (entry : First r k f 0 (initial r) cs) (budget : Steps r k f 0 cs)
    (bound : ∀ t ≤ deadline r, f t ≤ r.b^(8+k)) : f (deadline r) < r.b^(8+k) :=
  trace_no_hit h.valid.shape h.valid.path h.margin entry budget bound

theorem no_hit (cert : Certified r) (hj : j ≤ r.h)
    (single : ∀ z, StrongScalar r z → Entry r z k (f 0) (start r j k) ∧ Single r z j k f)
    (many : ∀ cs, StrongSubdivision r cs → First r k f 0 (initial r) cs ∧ Steps r k f 0 cs)
    (bound : ∀ t ≤ deadline r, f t ≤ r.b^(8+k)) : f (deadline r) < r.b^(8+k) := by
  rcases cert with ⟨z, h⟩ | ⟨cs, h⟩
  · exact h.no_hit hj (single z h).1 (single z h).2 (bound _ (Nat.le_refl _))
  · exact h.no_hit (many cs h).1 (many cs h).2 bound

end Classification.General.Mass.Slack
