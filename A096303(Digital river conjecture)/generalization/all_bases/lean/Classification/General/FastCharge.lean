import Classification.General.FastGood
import Classification.General.FastPrice
import Classification.General.LinearComparison

/-!
Charge every good level passed by a whole jump in FastLines §1. The
common denominator is retained throughout. The final bound accounts for
the two endpoint intervals separately from the cost of all clock steps.
-/

namespace Classification.General.FastGood

open Mass

variable {b v p h t x y u H n lo den num : Nat} {z : Weight} {A : Int}

/-- A bound on the price of a jump, after clearing the digit weights. -/
def JumpPrice (z : Weight) (b v den num : Nat) : Prop :=
  ∀ g k : Nat, (b-1)*g ≤ b*k →
    den * z.q^(fastCost b v) * g * z.n^k ≤ num * z.n^(fastCost b v) * z.q^k

theorem fast_price (hb : 11 ≤ b) (hv : 2 ≤ v) :
    let z := fastWeight b v
    JumpPrice z b v (1000 * (z.q^(b-1))^v) (874 * (geom z b)^v) :=
  fun _ _ step => fast_jump hb hv step

/- The saving in digit weight is at least (b-1)/b times the jump length,
relative to the fixed cost. No rounding of this inequality is needed. -/
private theorem saving (hb : 2 ≤ b) (good : Good b v y) (hx : x < y) (hy : y ≤ u)
    (step : u + digits b t ≤ x + digits b x + b^v/2) :
    ∃ k : Nat, (b-1)*(u-x) ≤ b*k ∧ digits b t + k = digits b y + fastCost b v := by
  have hg := good x hx
  have hstep := Nat.mul_le_mul_left b (by omega : u-x + digits b t ≤ digits b x + b^v/2)
  rw [Nat.mul_add, Nat.mul_add] at hstep
  have hle : (b-1)*(u-x) + b*digits b t ≤ b*(digits b y + fastCost b v) := by
    have heq : digits b y + fastCost b v = digits b y + v*(b-1) + b^v/2 := by
      unfold fastCost
      omega
    have := Nat.le_mul_of_pos_left (u-x) (by omega : 0 < b)
    rw [heq, Nat.mul_add b _ (b^v/2), Nat.sub_mul, Nat.one_mul]
    omega
  have lower : digits b t ≤ digits b y + fastCost b v :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_left _ _) hle) (by omega)
  obtain ⟨k, h⟩ := Nat.exists_eq_add_of_le lower
  rw [h, Nat.mul_add] at hle
  exact ⟨k, by omega, h.symm⟩

theorem level_charge (hb : 2 ≤ b) (hz : z.Valid) (price : JumpPrice z b v den num)
    (ht : t < b^p) (inside : y < b^p) (hx : x < y) (hy : y ≤ u)
    (step : u + digits b t ≤ x + digits b x + b^v/2) :
    (u-x) * (den * keptWeight z b v p y) ≤ num * levelMass z b p t := by
  by_cases good : Good b v y
  · rw [keptWeight, if_pos good]
    obtain ⟨k, bound, eq⟩ := saving hb good hx hy step
    let c := fastCost b v
    have matchWeight : z.n^c * z.q^k * levelMass z b p y =
        z.n^k * z.q^c * levelMass z b p t := by
      unfold levelMass
      rw [← scaled_pad z (digits_power_bound hb inside),
          ← scaled_pad z (digits_power_bound hb ht), eq,
          show (b-1)*p+k+c = (b-1)*p+c+k by omega]
    have hp : 0 < z.n^c * z.q^k := Nat.mul_pos (Nat.pow_pos hz.1) (Nat.pow_pos hz.qpos)
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ = den * (u-x) * (z.n^c * z.q^k * levelMass z b p y) := by ac_rfl
      _ = den * (u-x) * (z.n^k * z.q^c * levelMass z b p t) := by rw [matchWeight]
      _ = den * z.q^c * (u-x) * z.n^k * levelMass z b p t := by ac_rfl
      _ ≤ num * z.n^c * z.q^k * levelMass z b p t :=
        Nat.mul_le_mul_right _ (price _ _ bound)
      _ = _ := by ac_rfl
  · simp [keptWeight, good]

/-- Cumulative retained mass through x, clipped to the full block. -/
def through (z : Weight) (b v p x : Nat) :=
  sumLevels (keptWeight z b v p) (min (x+1) (b^p))

theorem through_mono (z : Weight) (b v p : Nat) (h : x ≤ y) :
    through z b v p x ≤ through z b v p y :=
  sumLevels_mono _ (by omega)

theorem through_upper (hb : 2 ≤ b) (hz : z.Valid) (v : Nat) (hx : x+1 ≤ b^p) :
    through z b v p x ≤ cumulative z b p (x+1) := by
  rw [through, Nat.min_eq_left hx, ← levelMass_cumulative hb hz hx]
  apply sumLevels_le
  intro i _
  unfold keptWeight
  split <;> omega

theorem through_tail (hb : 2 ≤ b) (hz : z.Valid) (v p x : Nat) :
    keptMass z b v p ≤ through z b v p x +
      ((geom z b)^p - cumulative z b p (min (x+1) (b^p))) := by
  let k := min (x+1) (b^p)
  have hk : k ≤ b^p := Nat.min_le_right _ _
  have total : cumulative z b p k =
      through z b v p x + sumLevels (lostWeight z b v p) k := by
    rw [← levelMass_cumulative hb hz hk, through, ← sumLevels_plus]
    apply sumLevels_congr
    intro y _
    unfold keptWeight lostWeight
    split <;> simp
  have loss : sumLevels (lostWeight z b v p) k ≤ lostMass z b v p := sumLevels_mono _ hk
  have all := partition hb hz v p
  change keptMass z b v p ≤ through z b v p x + ((geom z b)^p - cumulative z b p k)
  omega

theorem whole_jump (hb : 2 ≤ b) (hz : z.Valid) (price : JumpPrice z b v den num)
    (ht : t < b^p) (step : u + digits b t ≤ x + digits b x + b^v/2) :
    den * through z b v p u ≤ den * through z b v p x + num * levelMass z b p t := by
  let l := min (x+1) (b^p)
  let r := min (u+1) (b^p)
  by_cases short : r ≤ l
  · exact Nat.le_trans (Nat.mul_le_mul_left den (sumLevels_mono _ short)) (Nat.le_add_right _ _)
  have heq : l = x+1 := by unfold l r at *; omega
  have len : r-l ≤ u-x := by unfold r; omega
  have hg : 0 < u-x := by omega
  let point := fun i => keptWeight z b v p (l+i)
  have sum : sumLevels (fun i => (u-x) * (den * point i)) (r-l) ≤
      sumLevels (fun _ => num * levelMass z b p t) (r-l) := by
    apply sumLevels_le
    intro i hi
    exact level_charge hb hz price ht (by unfold r at hi; omega : l+i < b^p)
      (by omega) (by unfold r at hi; omega) step
  rw [sumLevels_mul, sumLevels_mul, sumLevels_const] at sum
  have bound := Nat.le_of_mul_le_mul_left (Nat.le_trans sum (Nat.mul_le_mul_right _ len)) hg
  have split : through z b v p u = through z b v p x + sumLevels point (r-l) := by
    have h := sumLevels_split (keptWeight z b v p) l (r-l)
    rw [Nat.add_sub_of_le (by omega : l ≤ r)] at h
    exact h
  rw [split, Nat.mul_add]
  exact Nat.add_le_add_left bound _

theorem path_bound (hb : 2 ≤ b) (hz : z.Valid) (price : JumpPrice z b v den num)
    (ha : A.toNat ≤ b^v/2) (clock x : Nat → Nat) (start : x 0 ≤ H)
    (steps : ∀ i, i < n → ComparisonStep b H A (clock i) (x i) (x (i+1))) (h : Nat) :
    den * through z b v (h+v) (x n) ≤ den * through z b v (h+v) H +
      num * sumLevels (fun i => levelMass z b (h+v) (clock i % b^h)) n := by
  induction n with
  | zero =>
    exact Nat.le_trans (Nat.mul_le_mul_left _ (through_mono _ _ _ _ start))
      (Nat.le_add_right _ _)
  | succ n ih =>
    rcases steps n (Nat.lt_succ_self n) with fresh | ⟨u, hu, move⟩
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (through_mono _ _ _ _ fresh))
        (Nat.le_add_right _ _)
    have cost := digits_mod_power_le hb (clock n) h
    have size : clock n % b^h < b^(h+v) := Nat.lt_of_lt_of_le
      (Nat.mod_lt _ (Nat.pow_pos (by omega))) (Nat.pow_le_pow_right (by omega) (by omega))
    have jump := whole_jump hb hz price size
      (by omega : x (n+1) + digits b (clock n % b^h) ≤ u + digits b u + b^v/2)
    have prev := Nat.le_trans (Nat.mul_le_mul_left _ (through_mono _ _ _ _ hu))
      (ih fun i hi => steps i (by omega))
    rw [sumLevels, Nat.mul_add, ← Nat.add_assoc]
    exact Nat.le_trans jump (Nat.add_le_add_right prev _)

/-- On at most b^h distinct unit-stride clocks the total charge is at most
874/1000 of the full mass on b^(h+v) levels. The starts and endpoints can
be arbitrary, and the clocks can be taken in any order. -/
theorem unit_charge (hb : 11 ≤ b) (hv : 2 ≤ v) (ha : A.toNat ≤ b^v/2)
    {clock x : Nat → Nat} (clocks : UnitClocks clock lo n)
    (span : n ≤ b^h) (start : x 0 ≤ H)
    (steps : ∀ i, i < n → ComparisonStep b H A (clock i) (x i) (x (i+1))) :
    let z := fastWeight b v
    1000 * through z b v (h+v) (x n) ≤ 1000 * through z b v (h+v) H +
      874 * (geom z b)^(h+v) := by
  let z := fastWeight b v
  let q := (z.q^(b-1))^v
  have hz : z.Valid := fast_valid hb hv
  have hb2 : 2 ≤ b := by omega
  have hpath := path_bound hb2 hz (fast_price hb hv) ha clock x start steps h
  have cap := clocks.mass hb2 hz span v
  have hp : 0 < q := Nat.pow_pos (Nat.pow_pos hz.qpos)
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = 1000 * q * through z b v (h+v) (x n) := by ac_rfl
    _ ≤ 1000 * q * through z b v (h+v) H +
        874 * (geom z b)^v * ((geom z b)^h*q) :=
      Nat.le_trans hpath (Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _)
    _ = _ := by rw [Nat.add_mul, Nat.pow_add]; ac_rfl

/-- Finite endpoint form of FastLines §1. Only the omitted initial and
terminal masses can pay the difference between 7/8 and 874/1000. -/
theorem finite_charge (hb : 11 ≤ b) (hv : 2 ≤ v) (ha : A.toNat ≤ b^v/2)
    {x : Nat → Nat} (span : n ≤ b^h) (start : x 0 ≤ H)
    (steps : ∀ i, i < n → ComparisonStep b H A (lo+i) (x i) (x (i+1)))
    (small : H+1 ≤ b^(h+v)) :
    let z := fastWeight b v
    let T := (geom z b)^(h+v)
    1000 * keptMass z b v (h+v) ≤ 1000 * cumulative z b (h+v) (H+1) +
      874*T + 1000 * (T - cumulative z b (h+v) (min (x n+1) (b^(h+v)))) := by
  let z := fastWeight b v
  have hz : z.Valid := fast_valid hb hv
  have hb2 : 2 ≤ b := by omega
  have bound := unit_charge hb hv ha (UnitClocks.forward lo n) span start steps
  have first := through_upper hb2 hz v small
  have last := through_tail hb2 hz v (h+v) (x n)
  dsimp only at bound ⊢
  unfold z at first last
  omega

end Classification.General.FastGood
