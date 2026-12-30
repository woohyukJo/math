import Classification.General.WindowGrowth
import Classification.General.AlignedPrice
import Classification.General.MassRatioLimit
import Classification.General.LevelPair

/-!
Composition of the two prices in a record window. The observed gain is
compared to the core mass in local coordinates. The ratio of the core
mass to the input mass is an exact aligned price in the original grid.
-/

namespace Classification.General

open Mass LinePrice TerminatingLimit GridContinuity

namespace WindowPrice

/-- Exact equality of the product of two unreduced rational rates to a
third rate. Signed powers can introduce common factors on both sides. -/
def Product (x y out : Rate) : Prop :=
  x.num * y.num * out.den = x.den * y.den * out.num

theorem Product.powers (x : Rate) (a b : Int) : Product (x.pow a) (x.pow b) (x.pow (a+b)) := by
  have ex : a.toNat + b.toNat + (-(a+b)).toNat =
      (-a).toNat + (-b).toNat + (a+b).toNat := by omega
  simp only [Product, Rate.pow]
  calc
    _ = x.num^(a.toNat + b.toNat + (-(a+b)).toNat) *
        x.den^((-a).toNat + (-b).toNat + (a+b).toNat) := by
      simp only [Nat.pow_add]
      ac_rfl
    _ = x.num^((-a).toNat + (-b).toNat + (a+b).toNat) *
        x.den^(a.toNat + b.toNat + (-(a+b)).toNat) := by rw [ex]
    _ = _ := by
      simp only [Nat.pow_add]
      ac_rfl

theorem Product.mul {x y z f g h : Rate} (p : Product x y z) (q : Product f g h) :
    Product (x.mul f) (y.mul g) (z.mul h) := by
  unfold Product at p q
  simp only [Product, Rate.mul]
  calc
    _ = (x.num * y.num * z.den) * (f.num * g.num * h.den) := by ac_rfl
    _ = (x.den * y.den * z.num) * (f.den * g.den * h.num) := by rw [p, q]
    _ = _ := by ac_rfl

/-- Add the two signed exponents and the two coefficient differences.
The choice of local reference coefficient a₀ cancels. -/
theorem Product.lines (r : Request) (z : Weight) (A c₀ a₀ c u v : Int) :
    Product (line r z A c₀ u) (line r z a₀ (a₀+c) v)
      (line r z A (c₀+c) (u+v)) := by
  unfold line
  rw [show a₀+c-a₀ = c by omega, show c₀+c-A = c₀-A+c by omega]
  exact (powers _ u v).mul (powers _ (c₀-A) c)

theorem Product.transfer {x y out : Rate} {P Q : Nat}
    (eq : Product x y out) (hx : x.Positive) (hy : y.Positive)
    (le : P*x.den*y.den ≤ Q*x.num*y.num) : P*out.den ≤ Q*out.num := by
  unfold Product at eq
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hx.2 hy.2)
  calc
    _ = P*x.den*y.den*out.den := by ac_rfl
    _ ≤ Q*x.num*y.num*out.den := Nat.mul_le_mul_right _ le
    _ = Q*(x.num*y.num*out.den) := by ac_rfl
    _ = Q*(x.den*y.den*out.num) := by rw [eq]
    _ = _ := by ac_rfl

theorem line_positive {r : Request} {z : Weight} (hb : 2 ≤ r.b) (hz : z.Valid)
    (A c v : Int) : (line r z A c v).Positive := by
  have hl : (lengthPrice r z).Positive :=
    ⟨geom_pos hz (by omega), Nat.pow_pos hz.qpos⟩
  exact (hl.pow _).mul ((weight_pos hz).pow _)

end WindowPrice

namespace RecordWindow

variable {b M P Q D V t : Nat} {A : Int} {z : Weight} {r : Request} {σ : Nat → Nat}

abbrev coreMass (W : RecordWindow b A z M P Q D V t) :=
  AlignedPrice.increment z b W.H W.u W.k

abbrev coreCoefficient (W : RecordWindow b A z M P Q D V t) :=
  cellCoefficient b W.i W.u A

abbrev depthDrop (W : RecordWindow b A z M P Q D V t) := W.h - W.k

theorem coreMass_pos (W : RecordWindow b A z M P Q D V t) : 0 < W.coreMass :=
  AlignedPrice.increment_pos W.base2 W.weight W.full

/-- The core coefficient and the depth drop are constant on one strictly
increasing subsequence. No growth assumption on the original index σ
is needed to extract it. -/
theorem constant_prefixes (R : ∀ n, RecordWindow b A z M P Q D V (σ n)) :
    ∃ (ρ : Nat → Nat) (c₀ : Int) (r₀ : Nat), Increasing ρ ∧ c₀.natAbs ≤ D ∧ r₀ ≤ D ∧
      ∀ n, (R (ρ n)).coreCoefficient = c₀ ∧ (R (ρ n)).depthDrop = r₀ := by
  let code := fun n => ((R n).coreCoefficient + (D : Int)).toNat
  have bounds (n : Nat) : -↑D ≤ (R n).coreCoefficient ∧ (R n).coreCoefficient ≤ ↑D := by
    have h : (R n).coreCoefficient.natAbs ≤ D := (R n).focus.core.coeff
    omega
  have hc : Eventually fun n => code n ≤ D+D := by
    refine ⟨0, ?_⟩
    intro n _
    have := bounds n
    unfold code
    omega
  obtain ⟨α, inc, a, eq⟩ := constant_subsequence hc
  have hd : Eventually fun n => (R (α n)).depthDrop ≤ D := by
    refine ⟨0, ?_⟩
    intro n _
    exact Nat.sub_le_iff_le_add.mpr (by
      rw [Nat.add_comm]; exact (R (α n)).focus.core.depth)
  obtain ⟨β, inc', r₀, fixed⟩ := constant_subsequence hd
  have heq (n : Nat) : (R (α n)).coreCoefficient = (a : Int) - D := by
    have h := eq n
    have := bounds (α n)
    unfold code at h
    omega
  refine ⟨fun n => α (β n), (a : Int) - D, r₀,
    fun _ _ lt => inc _ _ (inc' _ _ lt), ?_, ?_, fun n => ⟨heq _, fixed n⟩⟩
  · rw [← heq 0]
    exact (R (α 0)).focus.core.coeff
  · rw [← fixed 0]
    exact Nat.sub_le_iff_le_add.mpr (by
      rw [Nat.add_comm]; exact (R (α (β 0))).focus.core.depth)

/-- Exact aligned mass ratio for the core, including the sign of the
relative depth and the digit sum of the time prefix. -/
theorem core_price (W : RecordWindow r.b A z M P Q D V t) :
    W.coreMass * (line r z A W.coreCoefficient (-(W.depthDrop : Int))).den =
      W.mass * (line r z A W.coreCoefficient (-(W.depthDrop : Int))).num := by
  have eq := AlignedPrice.exact_price (r := r) W.base2 W.weight A
    (show r.b^W.k ∣ W.u from W.focus.core.fits.aligned)
    (show r.b^W.h ∣ W.start from W.inside.aligned) W.full W.inside.last
  have order := W.order
  have shift : (W.k : Int) - W.h = -(W.depthDrop : Int) := by unfold depthDrop; omega
  simp only [AlignedPrice.price, shift, start, digits_shift W.base2] at eq
  exact eq

/-- Rewrite the observed lower bound in units of the core mass. -/
theorem core_threshold (W : RecordWindow r.b A z M P Q D V t) :
    let rate := line r z A W.coreCoefficient (-(W.depthDrop : Int))
    P * rate.den * W.coreMass ≤ Q * rate.num * W.gain := by
  let rate := line r z A W.coreCoefficient (-(W.depthDrop : Int))
  have high : P * W.mass < Q * W.gain := W.high
  calc
    _ = P * (W.coreMass * rate.den) := by ac_rfl
    _ = P * (W.mass * rate.num) := by rw [W.core_price]
    _ = P * W.mass * rate.num := by ac_rfl
    _ ≤ Q * W.gain * rate.num := Nat.mul_le_mul_right _ (Nat.le_of_lt high)
    _ = _ := by ac_rfl

variable {c₀ a₀ c v : Int} {r₀ p q i clock k m : Nat}

/-- Compose a limiting local price with an eventually fixed core price.
No rate of convergence of the gain/core ratio is required. -/
theorem compose_price (R : ∀ n, RecordWindow r.b A z M P Q D V (σ n))
    (stable : Eventually fun n => (R n).coreCoefficient = c₀ ∧ (R n).depthDrop = r₀)
    (ratio : Vanishing (fun n => (R n).coreMass)
      (fun n => p * (R n).coreMass) (fun n => q * (R n).gain))
    (hq : 0 < q)
    (price : p * (line r z a₀ (a₀+c) v).den = q * (line r z a₀ (a₀+c) v).num) :
    P * (line r z A (c₀+c) (v-r₀)).den ≤ Q * (line r z A (c₀+c) (v-r₀)).num := by
  let first := line r z A c₀ (-(r₀ : Int))
  let second := line r z a₀ (a₀+c) v
  have pos : Eventually fun n => 0 < (R n).coreMass := ⟨0, fun n _ => (R n).coreMass_pos⟩
  have limit : Vanishing (fun n => (R n).coreMass)
      (fun n => second.num * (R n).coreMass) (fun n => second.den * (R n).gain) :=
    MassRatioLimit.transfer hq ratio price
  have bound : Eventually fun n =>
      P * first.den * (R n).coreMass ≤ Q * first.num * (R n).gain := by
    apply stable.imp
    rintro n ⟨coeff, drop⟩
    have h := (R n).core_threshold (r := r)
    dsimp only at h
    rw [coeff, drop] at h
    exact h
  have crossed := MassRatioLimit.lower pos limit bound
  have identity := WindowPrice.Product.lines r z A c₀ a₀ c (-(r₀ : Int)) v
  have positive := WindowPrice.line_positive (r := r) (R 0).base2 (R 0).weight
  rw [show v-(r₀ : Int) = -(r₀ : Int)+v by omega]
  exact identity.transfer (positive _ _ _) (positive _ _ _) crossed

/-- The local coefficient and exponent in the form returned by
`LevelPair.Pair.price`. Both signs of k-m are allowed. -/
theorem matching_price (R : ∀ n, RecordWindow r.b A z M P Q D V (σ n))
    (stable : Eventually fun n => (R n).coreCoefficient = c₀ ∧ (R n).depthDrop = r₀)
    (ratio : Vanishing (fun n => (R n).coreMass)
      (fun n => p * (R n).coreMass) (fun n => q * (R n).gain))
    (hq : 0 < q)
    (price : p * (line r z a₀ (a₀ + digits r.b i - digits r.b clock) ((k : Int)-m)).den =
      q * (line r z a₀ (a₀ + digits r.b i - digits r.b clock) ((k : Int)-m)).num) :
    P * (line r z A (c₀ + digits r.b i - digits r.b clock) ((k : Int)-m-r₀)).den ≤
      Q * (line r z A (c₀ + digits r.b i - digits r.b clock) ((k : Int)-m-r₀)).num := by
  rw [Int.add_sub_assoc] at price ⊢
  exact compose_price R stable ratio hq price

/-- Apply the composition directly to an adjacent pair on its common grid. -/
theorem pair_price {idx scale C : Nat} {depth ticks : Nat → Nat → Nat}
    (R : ∀ n, RecordWindow r.b A z M P Q D V (σ n))
    (stable : Eventually fun n => (R n).coreCoefficient = c₀ ∧ (R n).depthDrop = r₀)
    (ratio : Vanishing (fun n => (R n).coreMass)
      (fun n => p * (R n).coreMass) (fun n => q * (R n).gain))
    (hq : 0 < q) (pair : LevelPair.Pair r.b depth ticks idx i m k)
    (inv : LevelPair.Inverse r.b C depth ticks)
    (eq : LevelPair.MassEq r.b z p q depth ticks idx i m (LevelPair.next r.b idx i m) scale) :
    P * (line r z A (c₀ + digits r.b i - digits r.b (ticks idx i)) ((k : Int)-m-r₀)).den ≤
      Q * (line r z A (c₀ + digits r.b i - digits r.b (ticks idx i)) ((k : Int)-m-r₀)).num := by
  have price := (pair.price (r := r) inv (R 0).base2 (R 0).weight 0 hq eq).2
  exact matching_price R stable ratio hq price

/-- If no prefixes have been fixed yet, pass to a single subsequence.
The vanishing error retains its normalization by the same core masses. -/
theorem subsequence_price (R : ∀ n, RecordWindow r.b A z M P Q D V (σ n))
    (ratio : Vanishing (fun n => (R n).coreMass)
      (fun n => p * (R n).coreMass) (fun n => q * (R n).gain))
    (hq : 0 < q)
    (price : p * (line r z a₀ (a₀ + digits r.b i - digits r.b clock) ((k : Int)-m)).den =
      q * (line r z a₀ (a₀ + digits r.b i - digits r.b clock) ((k : Int)-m)).num) :
    ∃ (ρ : Nat → Nat) (c₀ : Int) (r₀ : Nat), Increasing ρ ∧ c₀.natAbs ≤ D ∧ r₀ ≤ D ∧
      (∀ n, (R (ρ n)).coreCoefficient = c₀ ∧ (R (ρ n)).depthDrop = r₀) ∧
      P * (line r z A (c₀ + digits r.b i - digits r.b clock) ((k : Int)-m-r₀)).den ≤
        Q * (line r z A (c₀ + digits r.b i - digits r.b clock) ((k : Int)-m-r₀)).num := by
  obtain ⟨ρ, c₀, r₀, inc, hc, hr, fixed⟩ := constant_prefixes R
  refine ⟨ρ, c₀, r₀, inc, hc, hr, fixed, ?_⟩
  let W : ∀ n, RecordWindow r.b A z M P Q D V (σ (ρ n)) := fun n => R (ρ n)
  have limit : Vanishing (fun n => (W n).coreMass)
      (fun n => p * (W n).coreMass) (fun n => q * (W n).gain) :=
    fun m => (ratio m).subseq inc
  exact matching_price (σ := fun n => σ (ρ n)) W ⟨0, fun n _ => fixed n⟩ limit hq price

end RecordWindow
end Classification.General
