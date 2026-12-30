import Classification.General.LevelMass
import Classification.General.LinePrice

/-!
Exact Bernoulli mass ratios of two aligned cells at a common grid depth.
The starting indices are integers in the finest grid. The line price uses
their digit sums and the signed difference of the two remaining depths.
-/

namespace Classification.General.AlignedPrice

open Mass LinePrice

variable {r : Request} {z : Weight} {b H j k y u i P Q : Nat}

def increment (z : Weight) (b H y j : Nat) :=
  cumulative z b H (y+b^j) - cumulative z b H y

/-- The j low digits of y are zero. This bounds the exponent removed
    from the power of q even when the cell reaches the top endpoint. -/
theorem aligned_digits (hb : 2 ≤ b) (hy : b^j ∣ y) (last : y+b^j ≤ b^H) :
    j ≤ H ∧ digits b y ≤ (b-1)*(H-j) := by
  have hj : j ≤ H := by
    apply Nat.le_of_not_gt
    intro gt
    have := Nat.pow_lt_pow_of_lt hb gt
    omega
  obtain ⟨a, ha⟩ := hy
  rw [Nat.mul_comm] at ha
  rw [ha, ← Nat.succ_mul, ← Nat.pow_sub_mul_pow b hj] at last
  have ha' : a < b^(H-j) :=
    Nat.le_of_mul_le_mul_right last (Nat.pow_pos (by omega))
  rw [ha, digits_shift hb]
  exact ⟨hj, digits_power_bound hb ha'⟩

/-- Pointwise factorization by the fixed prefix of the cell. -/
theorem level_prefix (hb : 2 ≤ b) (z : Weight) (hy : b^j ∣ y)
    (last : y+b^j ≤ b^H) (hi : i < b^j) :
    levelMass z b H (y+i) = levelMass z b (H-j) y * levelMass z b j i := by
  obtain ⟨hj, dy⟩ := aligned_digits hb hy last
  have di := digits_power_bound hb hi
  have sum : digits b (y+i) = digits b y + digits b i := by
    obtain ⟨a, ha⟩ := hy
    rw [Nat.mul_comm] at ha
    rw [ha, digits_prefix hb _ _ _ hi, digits_shift hb]
  have exp : (b-1)*H - (digits b y + digits b i) =
      ((b-1)*(H-j) - digits b y) + ((b-1)*j - digits b i) := by
    have eq : (b-1)*(H-j) + (b-1)*j = (b-1)*H := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hj]
    omega
  unfold levelMass scaled
  rw [sum, exp, Nat.pow_add, Nat.pow_add]
  ac_rfl

/-- Every local cut has the same explicit prefix factor, including i = b^j. -/
theorem cumulative_prefix (hb : 2 ≤ b) (hz : z.Valid) (hy : b^j ∣ y)
    (last : y+b^j ≤ b^H) (hi : i ≤ b^j) :
    cumulative z b H (y+i) - cumulative z b H y =
      levelMass z b (H-j) y * cumulative z b j i := by
  have up : y+i ≤ b^H := Nat.le_trans (Nat.add_le_add_left hi _) last
  rw [← levelMass_cumulative hb hz up, ← levelMass_cumulative hb hz (by omega : y ≤ b^H),
    ← levelMass_cumulative hb hz hi, sumLevels_split, Nat.add_sub_cancel_left,
    ← sumLevels_mul]
  exact sumLevels_congr fun _ h => level_prefix hb z hy last (Nat.lt_of_lt_of_le h hi)

theorem increment_eq (hb : 2 ≤ b) (hz : z.Valid) (hy : b^j ∣ y)
    (last : y+b^j ≤ b^H) :
    increment z b H y j =
      z.n^(digits b y) * z.q^((b-1)*(H-j) - digits b y) * (geom z b)^j := by
  rw [increment, cumulative_prefix hb hz hy last (Nat.le_refl _), cumulative_top z (by omega)]
  rfl

theorem increment_pos (hb : 2 ≤ b) (hz : z.Valid) (last : y+b^j ≤ b^H) :
    0 < increment z b H y j :=
  Nat.sub_pos_of_lt (cumulative_strict hz (by omega)
    (Nat.lt_add_of_pos_right (Nat.pow_pos (by omega))) last)

abbrev price (r : Request) (z : Weight) (A : Int) (y j u k : Nat) :=
  line r z A (A + digits r.b y - digits r.b u) ((j : Int)-k)

theorem price_pos (hb : 2 ≤ r.b) (hz : z.Valid) (A : Int) (y j u k : Nat) :
    (price r z A y j u k).Positive := by
  have pos : (lengthPrice r z).Positive :=
    ⟨geom_pos hz (by omega : 0 < r.b), Nat.pow_pos hz.qpos⟩
  exact (pos.pow _).mul ((weight_pos hz).pow _)

private theorem collect (n q G D s e j vp vm cp cm : Nat) :
    n^s*q^e*G^j * ((q^D)^vp*G^vm*(q^cp*n^cm)) =
    n^(s+cm) * q^(e+D*vp+cp) * G^(j+vm) := by
  rw [Nat.pow_add, Nat.pow_add q, Nat.pow_add q, Nat.pow_mul q, Nat.pow_add G]
  ac_rfl

private theorem balance {D a b : Nat} (hj : j ≤ H) (hk : k ≤ H)
    (ha : a ≤ D*(H-j)) (hb : b ≤ D*(H-k))
    {vp vm cp cm : Nat} (hv : j+vm = k+vp) (hc : a+cm = b+cp) :
    D*(H-j)-a + D*vp + cp = D*(H-k)-b + D*vm + cm := by
  have ej : D*(H-j) + D*j = D*H := by rw [← Nat.mul_add, Nat.sub_add_cancel hj]
  have ek : D*(H-k) + D*k = D*H := by rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  have ev := congrArg (D * ·) hv
  simp only [Nat.mul_add] at ev
  omega

/-- The ratio of the y-cell to the u-cell is exactly
    L_z^(j−k) z^(s_b(y)−s_b(u)). No order on j and k or on the two digit
    sums is required, and the ambient coefficient A is arbitrary. -/
theorem exact_price (hb : 2 ≤ r.b) (hz : z.Valid) (A : Int)
    (hy : r.b^j ∣ y) (hu : r.b^k ∣ u)
    (ey : y+r.b^j ≤ r.b^H) (eu : u+r.b^k ≤ r.b^H) :
    increment z r.b H y j * (price r z A y j u k).den =
      increment z r.b H u k * (price r z A y j u k).num := by
  obtain ⟨hj, dy⟩ := aligned_digits hb hy ey
  obtain ⟨hk, du⟩ := aligned_digits hb hu eu
  let v : Int := (j : Int)-k
  let c : Int := A + digits r.b y - digits r.b u - A
  have hv : j+(-v).toNat = k+v.toNat := by unfold v; omega
  have hc : digits r.b y+(-c).toNat = digits r.b u+c.toNat := by unfold c; omega
  have hq := balance hj hk dy du hv hc
  rw [increment_eq hb hz hy ey, increment_eq hb hz hu eu]
  simp only [price, line, Rate.mul, Rate.pow, lengthPrice, weight]
  rw [collect, Nat.mul_comm ((geom z r.b)^v.toNat), Nat.mul_comm (z.n^c.toNat),
    collect, hv, hc, hq]

/-- Both aligned increments and both components of the line price are
    positive, so the cross multiplication compares genuine ratios. -/
theorem cells (hb : 2 ≤ r.b) (hz : z.Valid) (A : Int)
    (hy : r.b^j ∣ y) (hu : r.b^k ∣ u)
    (ey : y+r.b^j ≤ r.b^H) (eu : u+r.b^k ≤ r.b^H) :
    0 < increment z r.b H y j ∧ 0 < increment z r.b H u k ∧
    (price r z A y j u k).Positive ∧
    increment z r.b H y j * (price r z A y j u k).den =
      increment z r.b H u k * (price r z A y j u k).num :=
  ⟨increment_pos hb hz ey, increment_pos hb hz eu, price_pos hb hz A y j u k,
    exact_price hb hz A hy hu ey eu⟩

theorem proportional_eq (hb : 2 ≤ r.b) (hz : z.Valid) (A : Int)
    (hy : r.b^j ∣ y) (hu : r.b^k ∣ u)
    (ey : y+r.b^j ≤ r.b^H) (eu : u+r.b^k ≤ r.b^H)
    (propn : Q * increment z r.b H y j = P * increment z r.b H u k) :
    P * (price r z A y j u k).den = Q * (price r z A y j u k).num := by
  apply Nat.mul_right_cancel (increment_pos hb hz eu)
  rw [Nat.mul_right_comm, ← propn, Nat.mul_assoc, exact_price hb hz A hy hu ey eu]
  ac_rfl

/-- If the mass ratio is supplied as P/Q, that ratio is the line price. -/
theorem proportional (hb : 2 ≤ r.b) (hz : z.Valid) (A : Int)
    (hy : r.b^j ∣ y) (hu : r.b^k ∣ u)
    (ey : y+r.b^j ≤ r.b^H) (eu : u+r.b^k ≤ r.b^H)
    (hq : 0 < Q)
    (propn : Q * increment z r.b H y j = P * increment z r.b H u k) :
    0 < P ∧ P * (price r z A y j u k).den = Q * (price r z A y j u k).num := by
  have pos := Nat.mul_pos hq (increment_pos hb hz ey)
  rw [propn] at pos
  exact ⟨Nat.pos_of_mul_pos_right pos, proportional_eq hb hz A hy hu ey eu propn⟩

/-- The coefficient bounds on this aligned pair are precisely the extra
    hypotheses needed to transfer the proportionality into equation (2). -/
theorem proportional_le {d a t A : Int} (h : Admissible r z)
    (params : LinePrice.Parameters r d a t A)
    (ok : LinePrice.Permitted r d a (A + digits r.b y - digits r.b u) ((j : Int)-k))
    (hy : r.b^j ∣ y) (hu : r.b^k ∣ u)
    (ey : y+r.b^j ≤ r.b^H) (eu : u+r.b^k ≤ r.b^H)
    (propn : Q * increment z r.b H y j = P * increment z r.b H u k) :
    P * (envelope r z A a).den ≤ Q * (envelope r z A a).num := by
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) h.shape.1
  have heq := proportional_eq hb h.weight A hy hu ey eu propn
  have bound : (price r z A y j u k).LE (envelope r z A a) := line_bound h params ok
  apply Nat.le_of_mul_le_mul_right _ (price_pos hb h.weight A y j u k).2
  rw [Nat.mul_right_comm P, heq, Nat.mul_assoc, Nat.mul_assoc Q]
  exact Nat.mul_le_mul_left Q bound

end Classification.General.AlignedPrice
