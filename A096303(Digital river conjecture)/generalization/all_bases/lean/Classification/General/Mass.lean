import Init

/-!
FiniteEntrance §2, scalar case. The fraction z = n/q is left unreduced.
All comparisons use positive common denominators. No approximation of
Bernoulli mass or assertion about a physical trajectory is made here.
-/

namespace Classification.General.Mass

/-- p = F−t, h = t−d, u = A−d, and v,w are in units of Q. -/
structure Request where
  b : Nat
  p : Nat
  h : Nat
  u : Nat
  v : Nat
  w : Nat

structure Weight where
  n : Nat
  q : Nat

abbrev Weight.Valid (z : Weight) := 0 < z.n ∧ z.n < z.q

def Request.ceiling (r : Request) := r.b*r.b/2 - (r.b+2)/3

abbrev Request.Valid (r : Request) :=
  11 ≤ r.b ∧ r.b ≤ 256 ∧ r.h ≤ r.u ∧ r.u < r.b ∧
  0 < r.v ∧ r.v < r.b ∧ r.h+r.w < r.b ∧ 3 ≤ r.p ∧ 2*r.p ≤ r.ceiling

/-- Numerator of 1+z+...+z^(b−1) with denominator q^(b−1). -/
def geom (z : Weight) (b : Nat) := (z.q^b-z.n^b)/(z.q-z.n)

/-- Common denominator q^K for z^i when i ≤ K. -/
def scaled (z : Weight) (K i : Nat) := z.n^i * z.q^(K-i)

/-- Numerator and denominator of L_z z^i. -/
def priceN (r : Request) (z : Weight) (i : Nat) := geom z r.b * z.n^i
def priceD (r : Request) (z : Weight) (i : Nat) := z.q^(r.b-1) * z.q^i

/-- Multiply the proposed hit inequality by z^(u−k) q^(b+u), where k = a−d.
    The left side below is 1−z^v + z^(b+u−k) in denominator q^(b+u). -/
def gapLeft (r : Request) (z : Weight) (k : Nat) :=
  (z.q^r.v-z.n^r.v) * z.q^(r.b+r.u-r.v) + scaled z (r.b+r.u) (r.b+r.u-k)

def gapRight (r : Request) (z : Weight) := scaled z (r.b+r.u) (r.u+r.w)

def scalarCheck (r : Request) (z : Weight) : Bool :=
  decide r.Valid && decide z.Valid &&
    decide (priceD r z r.h ≤ priceN r z r.h) &&
    decide (priceN r z r.p ≤ priceD r z r.p) &&
    decide (gapLeft r z r.h < gapRight r z)

variable {z : Weight} {r : Request}

theorem Weight.Valid.qpos (hz : z.Valid) : 0 < z.q := Nat.lt_trans hz.1 hz.2

/-- The closed form used by the checker exactly represents the digit sum. -/
def geomSum (z : Weight) : Nat → Nat
  | 0 => 0
  | b+1 => z.q * geomSum z b + z.n^b

theorem geom_identity (hz : z.Valid) (b : Nat) :
    z.q^b = z.n^b + geomSum z b * (z.q-z.n) := by
  induction b with
  | zero => simp [geomSum]
  | succ b ih =>
    have hn := Nat.add_sub_of_le (Nat.le_of_lt hz.2)
    calc
      z.q^(b+1) = (z.n^b + geomSum z b * (z.q-z.n)) * z.q := by
        rw [Nat.pow_succ, ← ih]
      _ = z.n^b * (z.n + (z.q-z.n)) + geomSum z b * (z.q-z.n) * z.q := by
        rw [hn, Nat.add_mul]
      _ = z.n^(b+1) + geomSum z (b+1) * (z.q-z.n) := by
        rw [Nat.mul_add, Nat.pow_succ, geomSum, Nat.add_mul]
        ac_rfl

theorem geom_eq_sum (hz : z.Valid) (b : Nat) : geom z b = geomSum z b := by
  rw [geom, geom_identity hz, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hz.2)]

theorem geom_succ (hz : z.Valid) (b : Nat) :
    geom z (b+1) = z.q * geom z b + z.n^b := by
  rw [geom_eq_sum hz, geomSum, geom_eq_sum hz]

theorem geom_pos (hz : z.Valid) {b : Nat} (hb : 0 < b) : 0 < geom z b := by
  cases b with
  | zero => omega
  | succ b =>
    rw [geom_succ hz]
    have := Nat.pow_pos hz.1 (n := b)
    omega

theorem scaled_exact {i K : Nat} (hi : i ≤ K) :
    scaled z K i * z.q^i = z.n^i * z.q^K := by
  rw [scaled, Nat.mul_assoc, Nat.pow_sub_mul_pow _ hi]

theorem scaled_antitone (hz : z.Valid) {K i j : Nat} (hij : i ≤ j) (hj : j ≤ K) :
    scaled z K j ≤ scaled z K i := by
  have eq : K-i = j-i + (K-j) := by omega
  unfold scaled
  rw [eq, Nat.pow_add, ← Nat.mul_assoc, ← Nat.pow_sub_mul_pow z.n hij,
    Nat.mul_comm (z.n^(j-i))]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_of_lt hz.2) _))

theorem priceD_pos (hz : z.Valid) (r : Request) (i : Nat) : 0 < priceD r z i :=
  Nat.mul_pos (Nat.pow_pos hz.qpos) (Nat.pow_pos hz.qpos)

/-- Never raise the large scalar witnesses to an exponent of order b².
    L_z z^p ≤ 1 propagates to every larger exponent. -/
theorem price_upper (hz : z.Valid) {i j : Nat}
    (hi : priceN r z i ≤ priceD r z i) (hij : i ≤ j) :
    priceN r z j ≤ priceD r z j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  unfold priceN priceD at *
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul hi (Nat.pow_le_pow_left (Nat.le_of_lt hz.2) k)

structure Admissible (r : Request) (z : Weight) : Prop where
  shape : r.Valid
  weight : z.Valid
  low : priceD r z r.h ≤ priceN r z r.h
  high : priceN r z (r.ceiling-r.p) ≤ priceD r z (r.ceiling-r.p)

structure Scalar (r : Request) (z : Weight) : Prop extends Admissible r z where
  unit : priceN r z r.p ≤ priceD r z r.p
  gap : ∀ k ≤ r.h, gapLeft r z k < gapRight r z

theorem scalar_sound (ok : scalarCheck r z = true) : Scalar r z := by
  simp only [scalarCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hr, hz⟩, low⟩, unit⟩, strict⟩ := ok
  have hp := hr.2.2.2.2.2.2.2.2
  refine ⟨⟨hr, hz, low, price_upper hz unit (by omega)⟩, unit, ?_⟩
  intro k hk
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (scaled_antitone hz (by omega) (by omega)) _) strict

/-- The finite contradiction needed from (3), for any k = a−d in range. -/
theorem scalar_no_hit (ok : scalarCheck r z = true) {k : Nat} (hk : k ≤ r.h)
    (hit : gapRight r z ≤ gapLeft r z k) : False :=
  Nat.not_le_of_gt ((scalar_sound ok).gap k hk) hit

structure ScalarCase where
  req : Request
  z : Weight

def ScalarCase.check (s : ScalarCase) := scalarCheck s.req s.z

/-- A strictly increasing key sequence rules out duplicate requests,
    independently of how many proposed weights exist for a request. -/
def Request.key (r : Request) :=
  ((((r.b*256 + r.p)*256 + r.h)*256 + r.u)*256 + r.v)*256 + r.w

def increasing : List Request → Nat → Bool
  | [], _ => true
  | x :: xs, k => decide (k < x.key) && increasing xs x.key

theorem increasing_nodup {xs : List Request} {k : Nat} (h : increasing xs k = true) :
    (∀ x ∈ xs, k < x.key) ∧ xs.Nodup := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    rw [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨gt, nd⟩ := ih h.2
    constructor
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact Nat.lt_trans h.1 (gt y hy)
    · exact List.nodup_cons.mpr ⟨fun hx => Nat.lt_irrefl _ (gt x hx), nd⟩

end Classification.General.Mass
