import Classification.General.Projection

/-! The inverse calculation of TwoDigitPassage (8). A deadline hit at
coefficient at most ceil(b/3) is forced to have coefficient one and
zero overshoot, provided its starting point is at least b+1 below P. -/
namespace Classification.General

namespace InverseHit

variable {b h lo w j r : Nat} {x : Nat → Nat} {A : Int}

/-- The deficit is signed at the deadline and nonnegative before it. -/
def v (P : Nat) (x : Nat → Nat) (j : Nat) : Int := (P : Int) - 1 - x (P-j)

private theorem base (hit : PortionHit b A (b^h) lo (b^h) x 0 w) :
    v (b^h) x 0 = -1-(w : Int) := by
  rw [v, Nat.sub_zero, hit.hit]
  omega

/-- Complement the low digits of both the state and the clock. -/
theorem inverse_step (hb : 2 ≤ b) (hit : PortionHit b A (b^h) lo (b^h) x 0 w)
    (available : lo+(j+1) ≤ b^h) (small : j < b) :
    0 ≤ v (b^h) x (j+1) ∧
      v (b^h) x (j+1) + digits b (v (b^h) x (j+1)).toNat = v (b^h) x j + A + j := by
  let t := b^h-(j+1)
  have left : lo ≤ t := by unfold t; omega
  have right : t < b^h := by unfold t; omega
  have below := hit.below t left right
  have state := digits_complement hb h (x t) below
  have clock := digits_complement hb h j (by omega)
  rw [digits_small hb _ small, show b^h-1-j = t by unfold t; omega] at clock
  have eq := hit.portion t left right
  rw [Chart.positive, show t+1 = b^h-j by unfold t; omega] at eq
  have defv : v (b^h) x (j+1) = ↑(b^h-1-x t) := by
    change (↑(b^h : Nat) : Int) - 1 - x t = _
    omega
  rw [defv, Int.toNat_ofNat, v]
  omega

private theorem digit_of_step_le (hb : 2 ≤ b) {z : Int} (hz : 0 ≤ z)
    (le : z + digits b z.toNat ≤ b) : z < b ∧ (digits b z.toNat : Int) = z := by
  have one : digits b b = 1 := by
    have he := digits_digit hb 1 0 (by omega)
    simpa [digits_small hb 1 hb] using he
  have small : z.toNat < b := by
    by_cases eq : z.toNat = b
    · rw [eq, one] at le
      omega
    omega
  rw [digits_small hb _ small, Int.toNat_of_nonneg hz]
  omega

/-- A convenient inverse length is floor(b/6)+2. Its power of two
dominates the required range already by 2^n ≥ n+1. -/
theorem margin (hb : 2 ≤ b) (ha : A ≤ ↑((b+2)/3 : Nat)) :
    ∃ r : Nat, 0 < r ∧ r ≤ b ∧ 2*A+2*r ≤ (b : Int)+5 ∧
      2*A-2 < ↑(2^r : Nat) := by
  refine ⟨b/6+2, by omega, by omega, by omega, ?_⟩
  have := pow_grows (by decide : 2 ≤ 2) (b/6)
  rw [Nat.pow_add, show (2 : Nat)^2 = 4 by decide]
  omega

/-- The numerator in (8) is a positive multiple of 2^j throughout
the available inverse segment. This formulation needs no division. -/
theorem inverse_identity (hb : 2 ≤ b) (hit : PortionHit b A (b^h) lo (b^h) x 0 w)
    (ha : 2 ≤ A) (hr : r ≤ b) (fits : 2*A+2*r ≤ (b : Int)+5)
    (hj : j ≤ r) (available : lo+j ≤ b^h) :
    v (b^h) x j < b ∧ 0 < (j : Int)+A-2-v (b^h) x j ∧
      (↑(2^j : Nat) : Int) * ((j : Int)+A-2-v (b^h) x j) = A-1+w := by
  induction j with
  | zero =>
    rw [base hit, Nat.pow_zero, Int.ofNat_one, Int.one_mul]
    omega
  | succ j ih =>
    obtain ⟨_, pos, prev⟩ := ih (by omega) (by omega)
    obtain ⟨hz, step⟩ := inverse_step hb hit available (by omega)
    obtain ⟨small, digit⟩ := digit_of_step_le hb hz (by omega)
    have twice : 2*((↑(j+1) : Int)+A-2-v (b^h) x (j+1)) =
        (j : Int)+A-2-v (b^h) x j := by omega
    refine ⟨small, by omega, ?_⟩
    rw [Nat.pow_succ, Int.ofNat_mul, Int.ofNat_two, Int.mul_assoc, twice, prev]

/-- An exact hit at the deadline forces the exceptional zero-phase
case. If fewer than r steps are available, the inverse bound puts the
initial state within b of P, contradicting the entry bound. -/
theorem deadline (hb : 2 ≤ b) (hit : PortionHit b A (b^h) lo (b^h) x 0 w)
    (ha : A ≤ ↑((b+2)/3 : Nat)) (entry : x lo+b < b^h) : A = 1 ∧ w = 0 := by
  have hlen := hit.nonempty
  have hw : (w : Int)+1 ≤ A := by
    obtain ⟨hz, step⟩ := inverse_step hb hit (j := 0) (by omega) (by omega)
    rw [base hit] at step
    omega
  by_cases low : A < 2
  · omega
  obtain ⟨r, _, hr, fits, big⟩ := margin hb ha
  have available : lo+r ≤ b^h := by
    by_cases enough : lo+r ≤ b^h
    · exact enough
    have bad := (inverse_identity hb hit (by omega) hr fits
      (by omega : b^h-lo ≤ r) (by omega)).1
    rw [v, show b^h-(b^h-lo) = lo by omega] at bad
    omega
  obtain ⟨_, pos, eq⟩ := inverse_identity hb hit (by omega) hr fits (Nat.le_refl _) available
  have ge := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (r : Int)+A-2-v (b^h) x r)
    (Int.ofNat_nonneg (2^r))
  rw [Int.mul_one, eq] at ge
  omega

end InverseHit

variable {b h lo hi w τ : Nat} {x : Nat → Nat} {A : Int}

/-- The exceptional endpoint has phase zero. -/
theorem PortionHit.positive_of_nonzero (hit : PortionHit b A (b^h) lo hi x τ w)
    (hb : 2 ≤ b) (ha : A ≤ ↑((b+2)/3 : Nat)) (entry : x lo+b < b^h)
    (nonzero : Chart.phase A ⟨hi, ↑(x hi)⟩ % ↑(b-1) ≠ 0) : 1 ≤ τ := by
  by_cases hz : τ = 0
  · have time := hit.clock
    subst τ
    rw [Nat.add_zero] at time
    subst hi
    obtain ⟨hA, hw⟩ := InverseHit.deadline hb hit ha entry
    have eq : Chart.phase A ⟨b^h, ↑(x (b^h))⟩ = 0 := by
      simp only [Chart.phase, hit.hit, hw, Nat.add_zero]
      omega
    exact False.elim (nonzero (by rw [eq, Int.zero_emod]))
  omega

namespace Projection

theorem square_distance (hb : 3 ≤ b) (hh : 2 ≤ h) : square h+b < b^h := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hh
  clear hh
  unfold square
  induction k with
  | zero =>
    have := Nat.mul_le_mul_right b hb
    rw [Nat.add_zero, Nat.pow_succ, Nat.pow_one]
    omega
  | succ k ih =>
    let n := 2+k
    have pos : 0 < n := by unfold n; omega
    have := Nat.le_mul_of_pos_left n pos
    have := Nat.mul_le_mul_left (b^n) hb
    change n*n+b < b^n at ih
    change (n+1)*(n+1)+b < b^(n+1)
    rw [Nat.succ_mul, Nat.mul_succ, Nat.pow_succ]
    omega

/-- A nonzero label on the periodic part of doubling modulo b-1.
The modulus is allowed to be even. -/
def StableNonzero (b : Nat) (p : Int) : Prop :=
  p % ↑(b-1) ≠ 0 ∧ ∃ q : Nat, 0 < q ∧ ((2 : Int)^q*p) % ↑(b-1) = p % ↑(b-1)

private theorem two_add (a b : Nat) : (2 : Int)^(a+b) = 2^a*2^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

private theorem mul_mod_left {u v D : Int} (c : Int) (h : u % D = v % D) :
    c*u % D = c*v % D := by
  rw [Int.mul_emod, h, ← Int.mul_emod]

variable {p : Int}

theorem StableNonzero.ne (hp : StableNonzero b p) (t : Nat) :
    ((2 : Int)^t*p) % ↑(b-1) ≠ 0 := by
  obtain ⟨nonzero, q, hq, ret⟩ := hp
  have many (k : Nat) : ((2 : Int)^(q*k)*p) % ↑(b-1) = p % ↑(b-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, two_add, Int.mul_assoc, mul_mod_left _ ret, ih]
  intro zero
  have he := many t
  have ge := Nat.le_mul_of_pos_left t hq
  rw [show q*t = (q*t-t)+t from (Nat.sub_add_cancel ge).symm, two_add, Int.mul_assoc,
      mul_mod_left _ (zero.trans (Int.zero_emod _).symm), Int.mul_zero, Int.zero_emod] at he
  exact nonzero he.symm

theorem StableNonzero.advance (hp : StableNonzero b p) (k : Nat) :
    StableNonzero b ((2 : Int)^k*p) := by
  obtain ⟨q, hq, ret⟩ := hp.2
  refine ⟨hp.ne k, q, hq, ?_⟩
  rw [← Int.mul_assoc, ← two_add, Nat.add_comm q, two_add, Int.mul_assoc, mul_mod_left _ ret]

/-- For the quadratic entrance allowance the positive lead already holds
at every order at least two. -/
theorem positive_at (hb : 3 ≤ b) (ha : A ≤ ↑((b+2)/3 : Nat)) (hh : 2 ≤ h)
    {allowed : Int → Prop} (stable : ∀ p, allowed p → StableNonzero b p) :
    PositiveAt b A square (Phases b A allowed) h := by
  rintro τ w ⟨lo, hi, x, hit, init, p, ok, phase⟩
  have := square_distance hb hh
  apply hit.positive_of_nonzero (by omega) ha (by omega)
  have normal := phase hi (Nat.le_of_lt hit.nonempty) (Nat.le_refl _)
  unfold Chart.Normal at normal
  rw [normal]
  exact (stable p ok).ne hi

end Projection
end Classification.General
