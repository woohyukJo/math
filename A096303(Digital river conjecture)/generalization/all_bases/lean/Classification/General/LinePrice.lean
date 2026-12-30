import Classification.General.MassIntervals

/-!
The line-price estimate of FiniteEntrance §2, equation (2). The hypotheses
on which lines occur are explicit. Integer pairs represent unreduced
positive fractions. The proof does not use the finite data files.
-/

namespace Classification.General.LinePrice

open Mass

structure Rate where
  num : Nat
  den : Nat

def Rate.mul (x y : Rate) : Rate := ⟨x.num*y.num, x.den*y.den⟩

/-- Signed powers, with negative exponents interchanging the two factors. -/
def Rate.pow (x : Rate) (v : Int) : Rate :=
  ⟨x.num^v.toNat * x.den^(-v).toNat, x.den^v.toNat * x.num^(-v).toNat⟩

abbrev Rate.Positive (x : Rate) := 0 < x.num ∧ 0 < x.den
abbrev Rate.LE (x y : Rate) := x.num*y.den ≤ y.num*x.den

def weight (z : Weight) : Rate := ⟨z.n, z.q⟩
def lengthPrice (r : Request) (z : Weight) : Rate := ⟨geom z r.b, z.q^(r.b-1)⟩

/-- The line of slope b^v at coefficient c has price L_z^v z^(c−A). -/
def line (r : Request) (z : Weight) (A c v : Int) :=
  ((lengthPrice r z).pow v).mul ((weight z).pow (c-A))

/-- The two candidate normalized prices, 1 and L_z z^p, on a common scale. -/
def extra (r : Request) (z : Weight) : Rate :=
  ⟨max (priceD r z r.p) (priceN r z r.p), priceD r z r.p⟩

/-- z^(a−A) max(1,L_z z^p) with A ≥ a. -/
def envelope (r : Request) (z : Weight) (A a : Int) :=
  ((weight z).pow (a-A)).mul (extra r z)

structure Parameters (r : Request) (d a t A : Int) : Prop where
  lower : d ≤ a
  upper : a ≤ t
  cap : t ≤ ((r.b+2)/3 : Nat)
  height : t-d = r.h
  offset : A-d = r.u

/-- The four coefficient bounds supplied by the physical comparison. -/
structure Permitted (r : Request) (d a c v : Int) : Prop where
  slow : v < 0 → d ≤ c
  unit : v = 0 → a ≤ c
  first : v = 1 → a + r.p ≤ c
  fast : 2 ≤ v → (r.b^v.toNat / 2 : Nat) ≤ c

variable {r : Request} {z : Weight} {v d a t A c : Int} {i j k l m : Nat}

theorem Rate.Positive.mul {x y : Rate} (hx : x.Positive) (hy : y.Positive) :
    (x.mul y).Positive := ⟨Nat.mul_pos hx.1 hy.1, Nat.mul_pos hx.2 hy.2⟩

theorem Rate.Positive.pow {x : Rate} (hx : x.Positive) (v : Int) : (x.pow v).Positive :=
  ⟨Nat.mul_pos (Nat.pow_pos hx.1) (Nat.pow_pos hx.2),
   Nat.mul_pos (Nat.pow_pos hx.2) (Nat.pow_pos hx.1)⟩

theorem weight_pos (hz : z.Valid) : (weight z).Positive := ⟨hz.1, hz.qpos⟩

theorem line_pos (h : Admissible r z) (A c v : Int) : (line r z A c v).Positive := by
  have pos : (lengthPrice r z).Positive :=
    ⟨geom_pos h.weight h.shape.base, Nat.pow_pos h.weight.qpos⟩
  exact (pos.pow _).mul ((weight_pos h.weight).pow _)

theorem envelope_pos (h : Admissible r z) (A a : Int) : (envelope r z A a).Positive := by
  have hd := priceD_pos h.weight r r.p
  have pos : (extra r z).Positive := ⟨Nat.lt_of_lt_of_le hd (Nat.le_max_left _ _), hd⟩
  exact ((weight_pos h.weight).pow _).mul pos

/-- Linear lower bound on the fast coefficient at exponent m+2. -/
theorem fast_lower (hr : r.Valid) (m : Nat) :
    (r.b+2)/3 + r.p + (r.ceiling-r.p)*(m+1) ≤ r.b^(m+2)/2 := by
  have hp := hr.2.2.2.2.2.2.2.2
  have ppos := hr.2.2.2.2.2.2.2.1
  induction m with
  | zero =>
    change (r.b+2)/3 + r.p + (r.ceiling-r.p)*1 ≤ r.b^2/2
    rw [Nat.mul_one, Nat.pow_two]
    unfold Request.ceiling at *
    omega
  | succ m ih =>
    have h2 : 2 ≤ r.b := Nat.le_trans (by decide) hr.1
    have step : r.b^(m+2) ≤ r.b^(m+1+2)/2 := by
      rw [show m+1+2 = m+2+1 by omega, Nat.pow_succ, Nat.le_div_iff_mul_le (by decide)]
      exact Nat.mul_le_mul_left _ h2
    rw [Nat.mul_succ] at ih
    rw [Nat.mul_succ, Nat.mul_succ]
    omega

/- To compare (X/Y) z^(i−j) to one, keep both exponents unsigned.
   Only their difference matters. -/
private abbrev Compare (z : Weight) (X Y i j : Nat) :=
  X*z.n^i*z.q^j ≤ Y*z.q^i*z.n^j

private theorem shift {X Y : Nat} (hz : z.Valid) :
    Compare z X Y (i+k) (j+k) ↔ Compare z X Y i j := by
  have pos : 0 < z.n^k*z.q^k := Nat.mul_pos (Nat.pow_pos hz.1) (Nat.pow_pos hz.qpos)
  have left : X*z.n^(i+k)*z.q^(j+k) = X*z.n^i*z.q^j*(z.n^k*z.q^k) := by
    rw [Nat.pow_add, Nat.pow_add]
    ac_rfl
  have right : Y*z.q^(i+k)*z.n^(j+k) = Y*z.q^i*z.n^j*(z.n^k*z.q^k) := by
    rw [Nat.pow_add, Nat.pow_add]
    ac_rfl
  unfold Compare
  rw [left, right]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h pos, Nat.mul_le_mul_right _⟩

private theorem move {X Y : Nat} (hz : z.Valid) (h : Compare z X Y i j)
    (le : i+l ≤ k+j) : Compare z X Y k l := by
  obtain ⟨n, eq⟩ := Nat.exists_eq_add_of_le le
  have lift := (shift (k := l) hz).mpr h
  have inc := Nat.mul_le_mul lift (Nat.pow_le_pow_left (Nat.le_of_lt hz.2) n)
  apply (shift (k := j) hz).mp
  unfold Compare
  rw [eq, Nat.add_comm l j, Nat.pow_add z.n (i+l), Nat.pow_add z.q (i+l),
    ← Nat.mul_assoc X, ← Nat.mul_assoc Y, Nat.mul_right_comm _ (z.n^n),
    Nat.mul_right_comm _ (z.q^n)]
  exact inc

private theorem slow_bound (h : Admissible r z) (m : Nat) :
    Compare z ((z.q^(r.b-1))^(m+1) * (extra r z).den)
      ((geom z r.b)^(m+1) * (extra r z).num) 0 r.h := by
  have hd : z.q^(r.b-1) ≤ geom z r.b := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos h.weight.1 (n := r.h))
    exact Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_of_lt h.weight.2) _)) h.low
  have mx : (extra r z).den ≤ (extra r z).num := Nat.le_max_left _ _
  unfold Compare
  rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one,
    Nat.pow_succ, Nat.pow_succ (n := geom z r.b)]
  calc
    _ = ((z.q^(r.b-1))^m * (extra r z).den) * priceD r z r.h := by
      unfold priceD
      ac_rfl
    _ ≤ ((geom z r.b)^m * (extra r z).num) * priceN r z r.h :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hd _) mx) h.low
    _ = _ := by unfold priceN; ac_rfl

private theorem fast_bound (h : Admissible r z) (m : Nat) :
    Compare z ((geom z r.b)^(m+1) * (extra r z).den)
      ((z.q^(r.b-1))^(m+1) * (extra r z).num)
      (r.p + (r.ceiling-r.p)*m) 0 := by
  let K := r.ceiling-r.p
  have mx : priceN r z r.p ≤ (extra r z).num := Nat.le_max_right _ _
  unfold Compare
  rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one,
    Nat.pow_succ, Nat.pow_succ (n := z.q^(r.b-1)), Nat.pow_add, Nat.pow_add,
    Nat.pow_mul z.n, Nat.pow_mul z.q]
  calc
    _ = priceN r z r.p * (priceN r z K)^m * (extra r z).den := by
      unfold priceN K
      rw [Nat.mul_pow]
      ac_rfl
    _ ≤ (extra r z).num * (priceD r z K)^m * (extra r z).den :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul mx (Nat.pow_le_pow_left h.high m))
    _ = _ := by
      change _ * _ * priceD r z r.p = _
      unfold priceD K
      rw [Nat.mul_pow]
      ac_rfl

private theorem compare_signed (h : Admissible r z) (p : Parameters r d a t A)
    (ok : Permitted r d a c v) (diff : (i : Int)-j = c-a) :
    Compare z (((lengthPrice r z).pow v).num * (extra r z).den)
      (((lengthPrice r z).pow v).den * (extra r z).num) i j := by
  simp only [lengthPrice, Rate.pow]
  cases v with
  | negSucc m =>
    have slow := ok.slow (by omega)
    have ht := p.upper
    have hh := p.height
    simp only [Int.toNat_negSucc, Int.neg_negSucc, Int.toNat_ofNat, Nat.pow_zero,
      Nat.one_mul]
    exact move h.weight (slow_bound h m) (by omega)
  | ofNat n =>
    have neg : (-(Int.ofNat n)).toNat = 0 := by rw [Int.ofNat_eq_coe]; omega
    rw [neg]
    simp only [Int.ofNat_eq_coe, Int.toNat_ofNat, Nat.pow_zero, Nat.mul_one]
    cases n with
    | zero =>
      have unit := ok.unit rfl
      rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.one_mul]
      apply move (i := 0) (j := 0) h.weight _ (by omega)
      simp [Compare, extra, Nat.le_max_left]
    | succ m =>
      apply move h.weight (fast_bound h m)
      cases m with
      | zero =>
        have first := ok.first rfl
        rw [Nat.mul_zero]
        omega
      | succ m =>
        have fast := ok.fast (by rw [Int.ofNat_eq_coe]; omega)
        rw [Int.ofNat_eq_coe, Int.toNat_ofNat] at fast
        have bound := fast_lower h.shape m
        have ht := p.upper
        have hcap := p.cap
        change ((r.b^(m+2)/2 : Nat) : Int) ≤ c at fast
        omega

theorem Parameters.index (p : Parameters r d a t A) : (a-d).toNat ≤ r.h := by
  have := p.upper
  have := p.height
  omega

theorem Parameters.offset_eq (p : Parameters r d a t A) (hr : r.Valid) :
    a ≤ A ∧ (A-a).toNat = r.u-(a-d).toNat := by
  have hu := hr.2.2.1
  have hl := p.lower
  have ht := p.upper
  have hh := p.height
  have off := p.offset
  constructor <;> omega

theorem envelope_eq (hr : r.Valid) (p : Parameters r d a t A) (z : Weight) :
    envelope r z A a =
      ⟨z.q^(r.u-(a-d).toNat) * (extra r z).num,
       z.n^(r.u-(a-d).toNat) * (extra r z).den⟩ := by
  obtain ⟨ha, he⟩ := p.offset_eq hr
  simp [envelope, Rate.mul, Rate.pow, weight, show (a-A).toNat = 0 by omega,
    Int.neg_sub, he]

private theorem regroup {X Y P Q : Nat} (h : Compare z (X*P) (Y*Q) (i+k) j) :
    X*(z.n^i*z.q^j)*(z.n^k*P) ≤ z.q^k*Q*(Y*(z.q^i*z.n^j)) := by
  unfold Compare at h
  rw [Nat.pow_add, Nat.pow_add] at h
  calc
    _ = X*P*(z.n^i*z.n^k)*z.q^j := by ac_rfl
    _ ≤ Y*Q*(z.q^i*z.q^k)*z.n^j := h
    _ = _ := by ac_rfl

/-- Equation (2) for every signed exponent v and signed coefficient c.
    Both fractions have positive denominators by line_pos and envelope_pos. -/
theorem line_bound (h : Admissible r z) (p : Parameters r d a t A)
    (ok : Permitted r d a c v) :
    (line r z A c v).LE (envelope r z A a) := by
  obtain ⟨ha, he⟩ := p.offset_eq h.shape
  rw [envelope_eq h.shape p]
  have delta : (((c-A).toNat + (r.u-(a-d).toNat) : Nat) : Int) -
      (-(c-A)).toNat = c-a := by omega
  exact regroup (i := (c-A).toNat) (k := r.u-(a-d).toNat)
    (compare_signed h p ok delta)

/-- In the scalar case the price is at most the multiplier in ScalarBudget. -/
theorem scalar_bound (h : Scalar r z) (p : Parameters r d a t A)
    (ok : Permitted r d a c v) :
    (line r z A c v).num * z.n^(r.u-(a-d).toNat) ≤
      z.q^(r.u-(a-d).toNat) * (line r z A c v).den := by
  have bound := line_bound h.toAdmissible p ok
  rw [envelope_eq h.shape p] at bound
  simp only [Rate.LE, extra, Nat.max_eq_left h.unit] at bound
  rw [← Nat.mul_assoc, Nat.mul_right_comm _ (priceD r z r.p)] at bound
  exact Nat.le_of_mul_le_mul_right bound (priceD_pos h.weight _ _)

/-- With h = 0 this is the exact multiplier used for every cut of (4). -/
theorem interval_bound (h : Admissible r z) (zero : r.h = 0)
    (p : Parameters r d a t A) (ok : Permitted r d a c v) :
    (line r z A c v).num * factorD r z ≤ factorN r z * (line r z A c v).den := by
  have bound := line_bound h p ok
  have ix := p.index
  rw [envelope_eq h.shape p, show (a-d).toNat = 0 by omega, Nat.sub_zero] at bound
  exact bound

/-!
The rest of the file transports a mass estimate through the price bound.
The caller supplies the estimate by a line. Different cuts may use
different lines.
-/

/-- The increment inequality in common mass units. -/
abbrev Rate.Pays (x : Rate) (a₀ a₁ s₀ s₁ : Nat) :=
  x.den * (a₁-a₀) ≤ x.num * (s₁-s₀)

theorem Rate.Pays.transport {x : Rate} {a₀ a₁ s₀ s₁ D N : Nat}
    (pays : x.Pays a₀ a₁ s₀ s₁) (pos : x.Positive) (le : x.num*D ≤ N*x.den) :
    D * (a₁-a₀) ≤ N * (s₁-s₀) := by
  apply Nat.le_of_mul_le_mul_left _ pos.2
  calc
    _ = D * (x.den*(a₁-a₀)) := by rw [Nat.mul_left_comm]
    _ ≤ D * (x.num*(s₁-s₀)) := Nat.mul_le_mul_left _ pays
    _ = x.num*D*(s₁-s₀) := by rw [← Nat.mul_assoc, Nat.mul_comm D]
    _ ≤ N*x.den*(s₁-s₀) := Nat.mul_le_mul_right _ le
    _ = _ := by rw [Nat.mul_assoc, Nat.mul_left_comm N]

theorem Rate.Pays.additive {x : Rate} {a₀ a₁ s₀ s₁ D N : Nat}
    (pays : x.Pays a₀ a₁ s₀ s₁) (pos : x.Positive) (le : x.num*D ≤ N*x.den)
    (ht : s₀ ≤ s₁) : D*a₁ + N*s₀ ≤ D*a₀ + N*s₁ := by
  have bound := pays.transport pos le
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at bound
  have mono := Nat.mul_le_mul_left N ht
  omega

variable {f : Nat → Nat} {s x : Nat} {cut : Cut} {cs : List Cut}

def SingleLine (r : Request) (z : Weight) (d a A : Int) (k : Nat) (f : Nat → Nat) :=
  ∃ c v, Permitted r d a c v ∧ (line r z A c v).Pays
    (cumulative z r.b (8+k) (f 0))
    (cumulative z r.b (8+k) (f (deadline r))) 0
    (cumulative z r.b (8+k) (deadline r*r.b^k))

def CutLine (r : Request) (d a A : Int) (k : Nat) (f : Nat → Nat) (s : Nat) (cut : Cut) :=
  ∃ c v, Permitted r d a c v ∧ (line r cut.z A c v).Pays
    (cumulative cut.z r.b (8+k) (f s))
    (cumulative cut.z r.b (8+k) (f cut.time))
    (cumulative cut.z r.b (8+k) (s*r.b^k))
    (cumulative cut.z r.b (8+k) (cut.time*r.b^k))

def CutLines (r : Request) (d a A : Int) (k : Nat) (f : Nat → Nat) :
    Nat → List Cut → Prop
  | _, [] => True
  | s, cut :: tail => CutLine r d a A k f s cut ∧ CutLines r d a A k f cut.time tail

theorem scalar_budget (h : Scalar r z) (p : Parameters r d a t A)
    (src : SingleLine r z d a A k f) : ScalarBudget r z (a-d).toNat k f := by
  obtain ⟨c, v, ok, pay⟩ := src
  have out := pay.additive (line_pos h.toAdmissible A c v) (scalar_bound h p ok)
    (Nat.zero_le _)
  rw [Nat.mul_zero, Nat.add_zero] at out
  exact out

theorem step_budget (h : Step r s x cut) (zero : r.h = 0) (p : Parameters r d a t A)
    (src : CutLine r d a A k f s cut) : Budget r k f s cut := by
  obtain ⟨c, v, ok, pay⟩ := src
  have top : cut.time*r.b^k ≤ r.b^(8+k) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_trans h.time_le (Nat.le_of_lt h.shape.short))
  have mono := cumulative_mono h.weight h.shape.base
    (Nat.mul_le_mul_right (r.b^k) (Nat.le_of_lt h.later)) top
  exact pay.additive (line_pos h.toAdmissible A c v)
    (interval_bound h.toAdmissible zero p ok) mono

theorem follows (h : Trace r s x cs) (zero : r.h = 0) (p : Parameters r d a t A)
    (src : CutLines r d a A k f s cs) : Follows r k f s cs := by
  induction h with
  | done => exact trivial
  | more step _ ih =>
    rw [CutLines] at src
    rw [Follows]
    exact ⟨step_budget step zero p src.1, ih src.2⟩

/-- A record admitting the stated line comparisons satisfies the existing
    finite no-hit test. The scalar and subdivided branches share the same
    signed parameters throughout. -/
theorem no_hit (cert : (∃ z, Scalar r z) ∨ (∃ cs, Subdivision r cs))
    (p : Parameters r d a t A)
    (init : f 0 ≤ ((a-d).toNat+r.w)*r.b^7*r.b^k)
    (bound : ∀ s ≤ deadline r, f s ≤ r.b^(8+k))
    (single : ∀ z, Scalar r z → SingleLine r z d a A k f)
    (many : ∀ cs, Subdivision r cs → CutLines r d a A k f 0 cs) :
    f (deadline r) < r.b^(8+k) :=
  certified_no_hit cert p.index init bound
    (fun z h => scalar_budget h p (single z h))
    (fun cs h => follows h.path h.zero p (many cs h))

end Classification.General.LinePrice
