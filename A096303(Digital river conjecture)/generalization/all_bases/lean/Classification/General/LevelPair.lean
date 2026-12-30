import Classification.General.Rigidity
import Classification.General.TerminatingLimit
import Classification.General.CellPrice

/-!
Choosing two terminating levels for the rigidity argument. The inverse
clock at level i/b^n is p n i / b^(d n i). Representations need not be
reduced, and different levels may have unrelated denominator depths.
-/

namespace Classification.General.LevelPair

open Mass

abbrev Interior (b n i : Nat) := 0 < i ∧ i < b^n

def lift (b H n i : Nat) := i*b^(H-n)

/-- The next level on a finer grid of depth m. -/
def next (b n i m : Nat) := lift b m n i + 1

structure Inverse (b C : Nat) (d p : Nat → Nat → Nat) : Prop where
  range : ∀ n i, Interior b n i → p n i ≤ b^(d n i)
  digits_le : ∀ n i, Interior b n i → digits b (p n i) ≤ digits b i + C

/-- Signed digit difference at a minimizing interior level. -/
structure Least (b : Nat) (p : Nat → Nat → Nat) (n i : Nat) : Prop where
  interior : Interior b n i
  minimal : ∀ m j, Interior b m j →
    digits b i + digits b (p m j) ≤ digits b j + digits b (p n i)

/-- p/b^d < q/b^e < (p+1)/b^d in the original representations. -/
abbrev Small (b d p e q : Nat) :=
  p*b^e < q*b^d ∧ q*b^d < (p+1)*b^e

def SmallStep (b : Nat) (d p : Nat → Nat → Nat) (n i m : Nat) :=
  Small b (d n i) (p n i) (d m (next b n i m)) (p m (next b n i m))

def HasSmallSteps (b : Nat) (d p : Nat → Nat → Nat) :=
  ∀ n i, Interior b n i → ∃ m > n, SmallStep b d p n i m

/-- The higher inverse equals p/b^d + 1/b^k exactly. The numerator on
    its own grid is allowed to end in any number of zeros. -/
structure PowerStep (b d p e q k : Nat) : Prop where
  finer : d < k
  depth : k ≤ e
  exact : q = p*b^(e-d) + b^(e-k)
  aligned : b^(e-k) ∣ p*b^(e-d)

structure Pair (b : Nat) (d p : Nat → Nat → Nat) (n i m k : Nat) : Prop where
  least : Least b p n i
  finer : n < m
  inside : Interior b m (next b n i m)
  step : PowerStep b (d n i) (p n i) (d m (next b n i m)) (p m (next b n i m)) k

variable {b C n i m j k H D u e q P Q : Nat} {d p : Nat → Nat → Nat} {z : Weight}

private theorem minimum {S : Nat → Prop} (nonempty : ∃ a, S a) :
    ∃ a, S a ∧ ∀ c, S c → a ≤ c := by
  obtain ⟨a, ha⟩ := nonempty
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases lower : ∃ c < a, S c
    · obtain ⟨c, hc, yes⟩ := lower
      exact ih c hc yes
    · exact ⟨a, ha, fun c yes => Nat.le_of_not_gt fun lt => lower ⟨c, lt, yes⟩⟩

theorem Inverse.least (inv : Inverse b C d p) (hb : 2 ≤ b) : ∃ n i, Least b p n i := by
  let score (n i : Nat) := digits b i + C - digits b (p n i)
  let S (a : Nat) := ∃ n i, Interior b n i ∧ score n i = a
  have one : Interior b 1 1 := ⟨Nat.zero_lt_one, by rw [Nat.pow_one]; exact hb⟩
  obtain ⟨a, ⟨n, i, hi, eq⟩, best⟩ := minimum (S := S) ⟨_, 1, 1, one, rfl⟩
  refine ⟨n, i, hi, ?_⟩
  intro m j hj
  have cmp := best _ ⟨m, j, hj, rfl⟩
  have left := inv.digits_le n i hi
  have right := inv.digits_le m j hj
  unfold score at eq cmp
  omega

theorem next_interior (hb : 2 ≤ b) (hi : Interior b n i) (hm : n < m) :
    Interior b m (next b n i m) := by
  have pow := Nat.pow_lt_pow_of_lt hb (by omega : 0 < m-n)
  rw [Nat.pow_zero] at pow
  have le := Nat.mul_le_mul_right (b^(m-n)) hi.2
  rw [Nat.succ_mul, Nat.mul_comm (b^n), Nat.pow_sub_mul_pow _ (Nat.le_of_lt hm)] at le
  unfold Interior next lift
  exact ⟨Nat.succ_pos _, by omega⟩

theorem lift_le (hn : n ≤ H) (hi : i ≤ b^n) : lift b H n i ≤ b^H := by
  have le := Nat.mul_le_mul_right (b^(H-n)) hi
  rw [Nat.mul_comm (b^n), Nat.pow_sub_mul_pow _ hn] at le
  exact le

theorem lift_lift (hn : n ≤ m) (hm : m ≤ H) (b i : Nat) :
    lift b H m (lift b m n i) = lift b H n i := by
  unfold lift
  rw [Nat.mul_assoc, ← Nat.pow_add, show m-n+(H-m) = H-n by omega]

theorem lift_next (hn : n ≤ m) (hm : m ≤ H) (b i : Nat) :
    lift b H m (next b n i m) = lift b H n i + b^(H-m) := by
  rw [next, lift, Nat.succ_mul, ← lift_lift hn hm b i]
  rfl

theorem lift_aligned (b H n i : Nat) : b^(H-n) ∣ lift b H n i := Nat.dvd_mul_left _ _

theorem Small.finer (small : Small b D u e q) (hb : 2 ≤ b) : D < e := by
  apply Nat.lt_of_not_le
  intro le
  have pos : 0 < b^e := Nat.pow_pos (by omega)
  obtain ⟨h₁, h₂⟩ := small
  have eq : q*b^D = q*b^(D-e)*b^e := by rw [Nat.mul_assoc, Nat.pow_sub_mul_pow _ le]
  rw [eq] at h₁ h₂
  have l := (Nat.mul_lt_mul_right pos).mp h₁
  have r := (Nat.mul_lt_mul_right pos).mp h₂
  omega

theorem Small.on_grid (small : Small b D u e q) (hb : 2 ≤ b) :
    u*b^(e-D) < q ∧ q < u*b^(e-D) + b^(e-D) := by
  have le := Nat.le_of_lt (small.finer hb)
  have pos : 0 < b^D := Nat.pow_pos (by omega)
  obtain ⟨h₁, h₂⟩ := small
  rw [← Nat.pow_sub_mul_pow b le, ← Nat.mul_assoc] at h₁ h₂
  rw [Nat.succ_mul] at h₂
  exact ⟨(Nat.mul_lt_mul_right pos).mp h₁, (Nat.mul_lt_mul_right pos).mp h₂⟩

theorem PowerStep.on_grid (step : PowerStep b D u e q k) (he : e ≤ H) :
    lift b H e q = lift b H D u + b^(H-k) ∧ b^(H-k) ∣ lift b H D u := by
  have hk := step.depth
  have hd := step.finer
  constructor
  · rw [step.exact, lift, lift, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add,
      ← Nat.pow_add, show e-D+(H-e) = H-D by omega, show e-k+(H-e) = H-k by omega]
  · exact Nat.dvd_trans (Nat.pow_dvd_pow b (by omega : H-k ≤ H-D)) (lift_aligned _ _ _ _)

theorem PowerStep.fraction (step : PowerStep b D u e q k) :
    q*b^k = (u*b^(k-D) + 1)*b^e := by
  have h := step.depth
  have hd := step.finer
  rw [step.exact, Nat.add_mul, Nat.succ_mul, Nat.mul_assoc, Nat.mul_assoc u,
    Nat.pow_sub_mul_pow _ h, ← Nat.pow_add, ← Nat.pow_add,
    show e-D+k = k-D+e by omega]

theorem Least.matching (least : Least b p n i) (hb : 2 ≤ b)
    (hm : n < m) (small : SmallStep b d p n i m) :
    ∃ k, Pair b d p n i m k := by
  have interior := next_interior hb least.interior hm
  have cmp := least.minimal m _ interior
  let j := next b n i m
  let l := d m j - d n i
  let u := lift b (d m j) (d n i) (p n i)
  let w := p m j-u
  have lo : u < p m j := (Small.on_grid small hb).1
  have hi : p m j < u + b^l := (Small.on_grid small hb).2
  have eq : u+w = p m j := Nat.add_sub_of_le (Nat.le_of_lt lo)
  have pos : 0 < w := Nat.sub_pos_of_lt lo
  have less : w < b^l := by omega
  have cmp' : digits b (lift b m n i) + digits b (u+w) ≤
      digits b (lift b m n i+b^0) + digits b u := by
    rw [eq, Nat.pow_zero, show lift b m n i + 1 = j from rfl,
      show digits b (lift b m n i) = digits b i from digits_shift hb _ _,
      show digits b u = digits b (p n i) from digits_shift hb _ _]
    exact cmp
  have align : b^(0+1) ∣ lift b m n i :=
    Nat.dvd_trans (Nat.pow_dvd_pow b (by omega : 0+1 ≤ m-n)) (lift_aligned _ _ _ _)
  obtain ⟨a, ha, hw, div⟩ := Rigidity.matching_length hb align
    (lift_aligned b (d m j) (d n i) (p n i)) pos less cmp'
  have hdepth : a < d m j-d n i := ha
  have depth : d m j-(d m j-a) = a := by omega
  refine ⟨d m j-a, least, hm, interior, ?_⟩
  change PowerStep b (d n i) (p n i) (d m j) (p m j) (d m j-a)
  refine ⟨by omega, Nat.sub_le _ _, ?_, ?_⟩
  · rw [depth, ← hw]
    exact eq.symm
  · rw [depth]
    exact div

theorem choose (inv : Inverse b C d p) (hb : 2 ≤ b) (small : HasSmallSteps b d p) :
    ∃ n i m k, Pair b d p n i m k := by
  obtain ⟨n, i, least⟩ := inv.least hb
  obtain ⟨m, hm, step⟩ := small n i least.interior
  exact ⟨n, i, m, least.matching hb hm step⟩

/-! Only the differences for adjacent pairs are needed. The common
    denominator H in the hypothesis may be chosen separately for each pair. -/

structure MassEq (b : Nat) (z : Weight) (P Q : Nat) (d p : Nat → Nat → Nat)
    (n i m j H : Nat) : Prop where
  level₁ : n ≤ H
  level₂ : m ≤ H
  clock₁ : d n i ≤ H
  clock₂ : d m j ≤ H
  delta :
    Q * (cumulative z b H (lift b H m j) - cumulative z b H (lift b H n i)) =
    P * (cumulative z b H (lift b H (d m j) (p m j)) -
         cumulative z b H (lift b H (d n i) (p n i)))

def AdjacentLaw (b : Nat) (z : Weight) (P Q : Nat) (d p : Nat → Nat → Nat) :=
  ∀ n i m, Interior b n i → n < m →
    ∃ H, MassEq b z P Q d p n i m (next b n i m) H

def Proportional (b : Nat) (z : Weight) (P Q : Nat) (d p : Nat → Nat → Nat) :=
  ∀ n i m j, Interior b n i → Interior b m j → n ≤ m → lift b m n i < j →
    ∃ H, MassEq b z P Q d p n i m j H

theorem Proportional.adjacent (law : Proportional b z P Q d p) (hb : 2 ≤ b) :
    AdjacentLaw b z P Q d p :=
  fun n i m hi hm => law n i m _ hi (next_interior hb hi hm) (Nat.le_of_lt hm)
    (Nat.lt_succ_self _)

theorem cumulative_lift (hb : 2 ≤ b) (z : Weight) (hn : n ≤ H) (hi : i ≤ b^n) :
    cumulative z b H (lift b H n i) = cumulative z b n i * (geom z b)^(H-n) := by
  simpa only [lift, Nat.add_sub_of_le hn] using
    cumulative_refine z (by omega : 0 < b) hi (H-n)

/-- At depth H, one complete cylinder at the original clock precision D
    contributes at least geom^(H−D) integer units. -/
theorem clock_lower (hb : 2 ≤ b) (hz : z.Valid) (hd : D ≤ H)
    (large : lift b H D u + b^(H-D) ≤ q) (endq : q ≤ b^H) :
    (geom z b)^(H-D) ≤ cumulative z b H q - cumulative z b H (lift b H D u) := by
  have bp : 0 < b := by omega
  have unit : lift b H D (u+1) ≤ q := by
    rw [lift, Nat.succ_mul]
    exact large
  have fits : u+1 ≤ b^D := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos bp (n := H-D))
    rw [Nat.mul_comm (b^D), Nat.pow_sub_mul_pow _ hd]
    exact Nat.le_trans unit endq
  have mono := cumulative_mono hz bp unit endq
  rw [cumulative_lift hb z hd fits] at mono
  rw [cumulative_lift hb z hd (by omega : u ≤ b^D)]
  have rise := Nat.mul_le_mul_right ((geom z b)^(H-D))
    (cumulative_strict hz bp (Nat.lt_succ_self u) fits)
  rw [Nat.succ_mul] at rise
  exact Nat.le_sub_of_add_le' (Nat.le_trans rise mono)

/-- The adjacent output step occupies one cylinder at depth m. -/
theorem output_upper (hb : 2 ≤ b) (hz : z.Valid) (hi : Interior b n i)
    (hn : n < m) (hm : m ≤ H) :
    cumulative z b H (lift b H m (next b n i m)) - cumulative z b H (lift b H n i) ≤
    (z.q^(b-1))^m * (geom z b)^(H-m) := by
  have last := (next_interior hb hi hn).2
  have lt : lift b m n i < b^m := Nat.le_of_lt last
  rw [← lift_lift (Nat.le_of_lt hn) hm, next, cumulative_lift hb z hm lt,
    cumulative_lift hb z hm (Nat.le_of_lt lt), ← Nat.sub_mul,
    ← levelMass_cumulative hb hz lt, ← levelMass_cumulative hb hz (Nat.le_of_lt lt),
    sumLevels, Nat.add_sub_cancel_left]
  exact Nat.mul_le_mul_right _ (levelMass_le hb hz lt)

/-- At every sufficiently fine output resolution a single output cell,
    even with the factor Q, costs less than one original clock cell. -/
theorem small_mass (hb : 2 ≤ b) (hz : z.Valid) (n D Q : Nat) :
    ∃ N > n, ∀ m ≥ N, ∀ H ≥ m,
      Q * ((z.q^(b-1))^m * (geom z b)^(H-m)) < (geom z b)^(H-D) := by
  let peak := z.q^(b-1)
  let L := max (n+1) D
  let B := Q*peak^L+1
  have hp : 0 < peak := Nat.pow_pos hz.qpos
  have hg : 0 < geom z b := geom_pos hz (by omega)
  have hb' : 0 < B := Nat.succ_pos _
  obtain ⟨l, hl, fund⟩ := CellPrice.price_unit hp (CellPrice.geom_gap hb hz) hb'
  refine ⟨L+l, by unfold L; omega, ?_⟩
  intro m hm H hH
  have hmul : 1 ≤ (m-L)/l := (Nat.le_div_iff_mul_le hl).mpr (by omega)
  have big : B ≤ B^((m-L)/l) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hb' hmul
  have le : B * peak^(m-L) ≤ (geom z b)^(m-L) :=
    Nat.le_trans (Nat.mul_le_mul_right _ big) (fund _)
  have exp : m-L+(H-m) = H-L := by omega
  have dl : D ≤ L := Nat.le_max_right _ _
  calc
    _ = (Q*peak^L*peak^(m-L)) * (geom z b)^(H-m) := by
      rw [Nat.mul_assoc Q (peak^L), ← Nat.pow_add, Nat.add_sub_of_le (by omega : L ≤ m),
        Nat.mul_assoc]
    _ < (B*peak^(m-L)) * (geom z b)^(H-m) :=
      Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos hp)) (Nat.pow_pos hg)
    _ ≤ (geom z b)^(m-L)*(geom z b)^(H-m) := Nat.mul_le_mul_right _ le
    _ = (geom z b)^(H-L) := by rw [← Nat.pow_add, exp]
    _ ≤ (geom z b)^(H-D) := Nat.pow_le_pow_right hg (by omega)

private theorem grid_lt (hb : 2 ≤ b) (hd : D ≤ H) (he : e ≤ H)
    (lt : lift b H D u < lift b H e q) : u*b^e < q*b^D := by
  have bp : 0 < b := by omega
  have up := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos bp (n := D+e))
  unfold lift at up
  rw [Nat.mul_assoc, Nat.mul_assoc q, ← Nat.pow_add, ← Nat.pow_add,
    show H-D+(D+e) = e+H by omega, show H-e+(D+e) = D+H by omega,
    Nat.pow_add b e, Nat.pow_add b D, ← Nat.mul_assoc, ← Nat.mul_assoc q] at up
  exact (Nat.mul_lt_mul_right (Nat.pow_pos bp)).mp up

theorem MassEq.small (eq : MassEq b z P Q d p n i m (next b n i m) H)
    (inv : Inverse b C d p) (hb : 2 ≤ b) (hz : z.Valid) (hQ : 0 < Q)
    (hi : Interior b n i) (hn : n < m)
    (room : Q * ((z.q^(b-1))^m * (geom z b)^(H-m)) < (geom z b)^(H-d n i)) :
    SmallStep b d p n i m := by
  let j := next b n i m
  let u := lift b H (d n i) (p n i)
  let v := lift b H (d m j) (p m j)
  have bp : 0 < b := by omega
  have hj : Interior b m j := next_interior hb hi hn
  have posY : lift b H n i < lift b H m j := by
    unfold j
    rw [lift_next (Nat.le_of_lt hn) eq.level₂]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos bp)
  have lastY := lift_le eq.level₂ (Nat.le_of_lt hj.2)
  have lastU : u ≤ b^H := lift_le eq.clock₁ (inv.range _ _ hi)
  have lastV : v ≤ b^H := lift_le eq.clock₂ (inv.range _ _ hj)
  have positive := Nat.mul_pos hQ (Nat.sub_pos_of_lt (cumulative_strict hz bp posY lastY))
  have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left Q
    (output_upper hb hz hi hn eq.level₂)) room
  have delta : Q * (cumulative z b H (lift b H m j) - cumulative z b H (lift b H n i)) =
      P * (cumulative z b H v - cumulative z b H u) := eq.delta
  rw [delta] at positive bound
  have hp := Nat.pos_of_mul_pos_right positive
  have clockMass := Nat.sub_pos_iff_lt.mp (Nat.pos_of_mul_pos_left positive)
  have lo : u < v := Nat.lt_of_not_le fun back =>
    Nat.not_le_of_gt clockMass (cumulative_mono hz bp back lastU)
  have small : v < u + b^(H-d n i) := by
    apply Nat.lt_of_not_le
    intro wide
    have full := clock_lower hb hz eq.clock₁ wide lastV
    exact Nat.not_le_of_gt bound (Nat.le_trans full (Nat.le_mul_of_pos_left _ hp))
  have upper : v < lift b H (d n i) (p n i+1) := by
    rw [lift, Nat.succ_mul]
    exact small
  exact ⟨grid_lt hb eq.clock₁ eq.clock₂ lo, grid_lt hb eq.clock₂ eq.clock₁ upper⟩

/-- Every sufficiently fine adjacent output level works. No continuity
    assumption on the inverse assignment is needed. -/
theorem AdjacentLaw.eventually_small (law : AdjacentLaw b z P Q d p)
    (inv : Inverse b C d p) (hb : 2 ≤ b) (hz : z.Valid) (hQ : 0 < Q)
    (hi : Interior b n i) :
    ∃ N > n, ∀ m ≥ N, SmallStep b d p n i m := by
  obtain ⟨N, later, room⟩ := small_mass hb hz n (d n i) Q
  refine ⟨N, later, ?_⟩
  intro m hm
  have lt := Nat.lt_of_lt_of_le later hm
  obtain ⟨H, eq⟩ := law n i m hi lt
  exact eq.small inv hb hz hQ hi lt (room m hm H eq.level₂)

theorem AdjacentLaw.small_steps (law : AdjacentLaw b z P Q d p)
    (inv : Inverse b C d p) (hb : 2 ≤ b) (hz : z.Valid) (hQ : 0 < Q) :
    HasSmallSteps b d p := by
  intro n i hi
  obtain ⟨N, later, small⟩ := law.eventually_small inv hb hz hQ hi
  exact ⟨N, later, small N (Nat.le_refl _)⟩

theorem AdjacentLaw.pairs (law : AdjacentLaw b z P Q d p)
    (inv : Inverse b C d p) (hb : 2 ≤ b) (hz : z.Valid) (hQ : 0 < Q) :
    ∃ n i, Least b p n i ∧ ∃ N > n, ∀ m ≥ N, ∃ k, Pair b d p n i m k := by
  obtain ⟨n, i, least⟩ := inv.least hb
  obtain ⟨N, later, small⟩ := law.eventually_small inv hb hz hQ least.interior
  exact ⟨n, i, least, N, later, fun m hm =>
    least.matching hb (Nat.lt_of_lt_of_le later hm) (small m hm)⟩

theorem Proportional.pair (law : Proportional b z P Q d p)
    (inv : Inverse b C d p) (hb : 2 ≤ b) (hz : z.Valid) (hQ : 0 < Q) :
    ∃ n i m k, Pair b d p n i m k :=
  choose inv hb ((law.adjacent hb).small_steps inv hb hz hQ)

/-- Endpoints and alignments on every common grid, ready for
    Rigidity.equal_fractions and AlignedPrice.proportional. -/
theorem Pair.on_grid (pair : Pair b d p n i m k) (inv : Inverse b C d p)
    (hm : m ≤ H) (he : d m (next b n i m) ≤ H) :
    let y := lift b H n i
    let u := lift b H (d n i) (p n i)
    b^(H-m+1) ∣ y ∧ b^(H-k+1) ∣ u ∧
    lift b H m (next b n i m) = y+b^(H-m) ∧
    lift b H (d m (next b n i m)) (p m (next b n i m)) = u+b^(H-k) ∧
    y+b^(H-m) ≤ b^H ∧ u+b^(H-k) ≤ b^H := by
  have hn := pair.finer
  have hd := pair.step.finer
  have hk := pair.step.depth
  have dy := lift_next (Nat.le_of_lt hn) hm b i
  have du := (pair.step.on_grid he).1
  refine ⟨Nat.dvd_trans (Nat.pow_dvd_pow b (by omega : H-m+1 ≤ H-n)) (lift_aligned _ _ _ _),
    Nat.dvd_trans (Nat.pow_dvd_pow b (by omega : H-k+1 ≤ H-d n i)) (lift_aligned _ _ _ _),
    dy, du, ?_, ?_⟩
  · rw [← dy]
    exact lift_le hm (Nat.le_of_lt pair.inside.2)
  · rw [← du]
    exact lift_le he (inv.range _ _ pair.inside)

theorem Pair.price {r : Request} (pair : Pair r.b d p n i m k)
    (inv : Inverse r.b C d p) (hb : 2 ≤ r.b) (hz : z.Valid) (A : Int) (hQ : 0 < Q)
    (eq : MassEq r.b z P Q d p n i m (next r.b n i m) H) :
    0 < P ∧
    P * (LinePrice.line r z A (A + digits r.b i - digits r.b (p n i)) ((k : Int)-m)).den =
    Q * (LinePrice.line r z A (A + digits r.b i - digits r.b (p n i)) ((k : Int)-m)).num := by
  obtain ⟨ay, au, dy, du, ey, eu⟩ := pair.on_grid inv eq.level₂ eq.clock₂
  have propn := eq.delta
  rw [dy, du] at propn
  have result := AlignedPrice.proportional hb hz A
    (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ _)) ay)
    (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ _)) au) ey eu hQ propn
  have hm := eq.level₂
  have hk := Nat.le_trans pair.step.depth eq.clock₂
  have shift : ((H-m : Nat) : Int) - (H-k : Nat) = (k : Int)-m := by omega
  simpa only [AlignedPrice.price, lift, digits_shift hb, shift] using result

/-- The proportionality selects a single line price, with no prior bound
    on the clock denominator of the second level. -/
theorem AdjacentLaw.line_price {r : Request} (law : AdjacentLaw r.b z P Q d p)
    (inv : Inverse r.b C d p) (hb : 2 ≤ r.b) (hz : z.Valid) (A : Int) (hQ : 0 < Q) :
    ∃ n i m k, Pair r.b d p n i m k ∧ 0 < P ∧
      P * (LinePrice.line r z A (A + digits r.b i - digits r.b (p n i)) ((k : Int)-m)).den =
      Q * (LinePrice.line r z A (A + digits r.b i - digits r.b (p n i)) ((k : Int)-m)).num := by
  obtain ⟨n, i, m, k, pair⟩ := choose inv hb (law.small_steps inv hb hz hQ)
  obtain ⟨_, eq⟩ := law n i m pair.least.interior pair.finer
  exact ⟨n, i, m, k, pair, pair.price inv hb hz A hQ eq⟩

/-! Obtaining both inverse maps at once from the sparse-clock lemma. -/

private theorem code_lt (hb : 2 ≤ b) (hi : Interior b n i) (hn : n < m) (j : Nat) :
    b^n+i < b^m+j := by
  have step : b^n+b^n ≤ b^m := by
    have up := Nat.pow_le_pow_right (by omega : 0 < b) hn
    rw [Nat.pow_succ] at up
    rw [← Nat.mul_two]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hb) up
  have := hi.2
  omega

private theorem index_exists (hb : 2 ≤ b) (a : Nat) :
    ∃ s : Nat × Nat, Interior b s.1 s.2 ∧
      ∀ n i, Interior b n i → b^n+i = a → s = (n, i) := by
  by_cases hit : ∃ m j, Interior b m j ∧ b^m+j = a
  · obtain ⟨m, j, hj, eq⟩ := hit
    refine ⟨(m, j), hj, ?_⟩
    intro n i hi he
    rcases Nat.lt_trichotomy m n with lt | rfl | gt
    · have := code_lt hb hj lt i
      omega
    · have : j = i := by omega
      subst i
      rfl
    · have := code_lt hb hi gt j
      omega
  · exact ⟨(1, 1), ⟨Nat.zero_lt_one, by simpa using hb⟩,
      fun n i hi he => (hit ⟨n, i, hi, he⟩).elim⟩

/-- For each interior output i/b^n, the sequence of clock samples
    has a sparse approximation with digit budget s_b(i)+C. A single
    subsequence works for all levels. -/
theorem extract_inverse (hb : 2 ≤ b) {depth : Nat → Nat} {clock : Nat → Nat → Nat → Nat}
    {error : Nat → Nat → Nat} (deep : TerminatingLimit.Deep depth)
    (approx : ∀ n i, Interior b n i →
      TerminatingLimit.Approx b (digits b i+C) (error n i) depth (clock n i)) :
    ∃ σ d p, TerminatingLimit.Increasing σ ∧ Inverse b C d p ∧
      ∀ n i, Interior b n i → TerminatingLimit.Converges b
        (depth ∘ σ) (clock n i ∘ σ) (d n i) (p n i) := by
  let s (a : Nat) := Classical.choose (index_exists hb a)
  let K (a : Nat) := digits b (s a).2+C
  let budget (a : Nat) := error (s a).1 (s a).2
  let times (a : Nat) := clock (s a).1 (s a).2
  have all : ∀ a, TerminatingLimit.Approx b (K a) (budget a) depth (times a) :=
    fun a => approx _ _ (Classical.choose_spec (index_exists hb a)).1
  obtain ⟨σ, inc, limits⟩ := TerminatingLimit.common_depth hb deep all
  let d₀ (a : Nat) := Classical.choose (limits a)
  let p₀ (a : Nat) := Classical.choose (Classical.choose_spec (limits a))
  let d (n i : Nat) := d₀ (b^n+i)
  let p (n i : Nat) := p₀ (b^n+i)
  have spec (n i : Nat) (hi : Interior b n i) :
      TerminatingLimit.Sparse b (d n i) (digits b i+C) (p n i) ∧
      TerminatingLimit.Converges b (depth ∘ σ) (clock n i ∘ σ) (d n i) (p n i) := by
    have e : s (b^n+i) = (n, i) := (Classical.choose_spec (index_exists hb _)).2 _ _ hi rfl
    have out : TerminatingLimit.Sparse b (d n i) (K (b^n+i)) (p n i) ∧
        TerminatingLimit.Converges b (depth ∘ σ) (times (b^n+i) ∘ σ) (d n i) (p n i) :=
      Classical.choose_spec (Classical.choose_spec (limits (b^n+i)))
    simpa only [K, times, e] using out
  exact ⟨σ, d, p, inc, ⟨fun n i hi => (spec n i hi).1.1, fun n i hi => (spec n i hi).1.2⟩,
    fun n i hi => (spec n i hi).2⟩

end Classification.General.LevelPair
