import Classification.General.AlignedPrice
import Classification.General.CoefficientGrowth

/-!
Uniform bounds for the price of a spatial cell inside one time cell.
The grade records the larger of the digit excess and the relative depth,
in separate fixed units. Everything is measured in a common integer grid.
-/

namespace Classification.General.CellPrice
open Mass AlignedPrice

variable {b H h y u k m l U : Nat} {z : Weight}

/-- A nonnegative grade for a spatial cell of size b^k and start y,
inside a time window of size b^h and start u. -/
def grade (b m l h u y k : Nat) : Nat :=
  max ((digits b y-digits b u)/m) ((h-k)/l)

structure Units (b : Nat) (z : Weight) (m l : Nat) : Prop where
  md : 0 < m
  ld : 0 < l
  digit : ∀ c, (2*b)^(c/m)*z.n^c ≤ z.q^c
  depth : ∀ c, ((2*b)^(c/l))^2*(z.q^(b-1))^c ≤ (geom z b)^c

/-- For a shorter output cell, write the exact ratio without negative
powers. The two differences are the positive and negative digit excess. -/
theorem ratio (hb : 2 ≤ b) (hz : z.Valid)
    (hy : b^k ∣ y) (hu : b^h ∣ u) (ey : y+b^k ≤ b^H) (eu : u+b^h ≤ b^H)
    (hl : k ≤ h) :
    increment z b H y k * ((geom z b)^(h-k) *
        (z.q^(digits b y-digits b u) * z.n^(digits b u-digits b y))) =
    increment z b H u h * ((z.q^(b-1))^(h-k) *
        (z.n^(digits b y-digits b u) * z.q^(digits b u-digits b y))) := by
  let r : Request := ⟨b,0,0,0,0,0⟩
  have eq := exact_price (r:=r) hb hz 0 hy hu ey eu
  dsimp only [price,LinePrice.line,LinePrice.Rate.mul,LinePrice.Rate.pow,
    LinePrice.lengthPrice,LinePrice.weight,r] at eq
  simp only [Int.zero_add, Int.sub_zero,
    show ((k : Int)-h).toNat = 0 by omega,
    show (-((k : Int)-h)).toNat = h-k by omega,
    show ((digits b y : Int)-digits b u).toNat = digits b y-digits b u by omega,
    show (-((digits b y : Int)-digits b u)).toNat = digits b u-digits b y by omega,
    Nat.pow_zero, Nat.one_mul] at eq
  exact eq

theorem geom_gap (hb : 2 ≤ b) (hz : z.Valid) : z.q^(b-1) < geom z b := by
  have step := before_succ hz (show 1 < b from hb)
  have eq : before z b 1 = z.q^(b-1) := by
    have ez := before_succ hz (show 0 < b by omega)
    simpa [before_zero, digit, scaled] using ez
  have pos := digit_pos hz b 1
  have endCap := before_mono hz (show 1+1 ≤ b by omega) (Nat.le_refl b)
  rw [before_all] at endCap
  omega

/-- Every factor strictly greater than one eventually exceeds any
fixed integer. This version also controls all intermediate exponents. -/
theorem price_unit {x y B : Nat} (pos : 0 < x) (gt : x < y) (bound : 0 < B) :
    ∃ l > 0, ∀ t : Nat, B^(t/l) * x^t ≤ y^t := by
  let l := B*x
  have hl : 0 < l := Nat.mul_pos bound pos
  have hz : Weight.Valid ⟨x,y⟩ := ⟨pos,gt⟩
  have initial : B*x^l ≤ y^l := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_right_comm]
    exact inverse_power hz l
  refine ⟨l,hl,?_⟩
  intro t
  have block := Nat.pow_le_pow_left initial (t/l)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at block
  have pad := Nat.mul_le_mul block (Nat.pow_le_pow_left (Nat.le_of_lt gt) (t%l))
  rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.div_add_mod] at pad
  exact pad

theorem units (hb : 2 ≤ b) (hz : z.Valid) : ∃ m l, Units b z m l := by
  obtain ⟨m,hm,digit⟩ := price_unit hz.1 hz.2 (show 0 < 2*b by omega)
  obtain ⟨l,hl,depth⟩ := price_unit (Nat.pow_pos hz.qpos) (geom_gap hb hz)
    (show 0 < (2*b)^2 from Nat.pow_pos (by omega))
  refine ⟨m,l,hm,hl,digit,?_⟩
  intro c
  rw [← Nat.pow_mul,Nat.mul_comm (c/l),Nat.pow_mul]
  exact depth c

/-- A large deficit in the digit sum is harmless on deep cells. On
the other cells, a crossing estimate gives the uniform cap U. -/
theorem discounted (hb : 2 ≤ b) (hz : z.Valid) (scale : Units b z m l)
    (hy : b^k ∣ y) (hu : b^h ∣ u) (ey : y+b^k ≤ b^H) (eu : u+b^h ≤ b^H)
    (hl : k ≤ h)
    (cap : digits b u - digits b y ≤ U ∨ z.q^(digits b u - digits b y) ≤ (2*b)^((h-k)/l)) :
    (2*b)^grade b m l h u y k * increment z b H y k ≤
      z.q^U * increment z b H u h := by
  let a := digits b y - digits b u
  let c := digits b u - digits b y
  let d := h-k
  let R := (2*b)^(d/l)
  let D := (2*b)^(a/m)
  have hn := hz.1
  have hq := hz.qpos
  have pay : z.q^c ≤ R*z.q^U := by
    rcases cap with low | high
    · exact Nat.le_trans (Nat.pow_le_pow_right hq low)
        (Nat.le_mul_of_pos_left _ (by unfold R; exact Nat.pow_pos (by omega)))
    exact Nat.le_trans high (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq))
  have f : (2*b)^grade b m l h u y k ≤ D*R := by
    unfold D R grade a d
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (Nat.max_le.mpr
      ⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩)
  have ratioCap : (2*b)^grade b m l h u y k * ((z.q^(b-1))^d * (z.n^a * z.q^c)) ≤
      z.q^U*((geom z b)^d * (z.q^a*z.n^c)) := by
    calc
      _ ≤ (D*R)*((z.q^(b-1))^d * (z.n^a * (R*z.q^U))) :=
        Nat.mul_le_mul f (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ pay))
      _ = z.q^U*((R^2*(z.q^(b-1))^d)*(D*z.n^a)) := by rw [Nat.pow_two]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (scale.depth d) (Nat.le_trans (scale.digit a)
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn))))
  have den : 0 < (geom z b)^d * (z.q^a*z.n^c) :=
    Nat.mul_pos (Nat.pow_pos (geom_pos hz (by omega))) (Nat.mul_pos (Nat.pow_pos hq) (Nat.pow_pos hn))
  apply Nat.le_of_mul_le_mul_right _ den
  unfold d a c
  rw [Nat.mul_assoc,ratio hb hz hy hu ey eu hl,Nat.mul_assoc (z.q^U),
    Nat.mul_left_comm _ (increment z b H u h),Nat.mul_left_comm (z.q^U)]
  exact Nat.mul_le_mul_left _ ratioCap

/-- The depth alternative of the previous bound holds automatically
beyond a fixed cutoff at each fixed time resolution. -/
theorem deep {res : Nat} (hb : 2 ≤ b) (hz : z.Valid) (hl : 0 < l)
    (hu : b^h ∣ u) (eu : u+b^h ≤ b^(res+h))
    (hd : l*z.q^((b-1)*res) ≤ h-k) :
    z.q^(digits b u - digits b y) ≤ (2*b)^((h-k)/l) := by
  have ds := (aligned_digits hb hu eu).2
  rw [Nat.add_sub_cancel] at ds
  have bound := (Nat.le_div_iff_mul_le hl).mpr (by rw [Nat.mul_comm]; exact hd :
    z.q^((b-1)*res)*l ≤ h-k)
  exact Nat.le_trans (Nat.pow_le_pow_right hz.qpos (by omega))
    (Nat.le_trans bound (Nat.le_of_lt (pow_grows (by omega : 2 ≤ 2*b) _)))

end Classification.General.CellPrice
