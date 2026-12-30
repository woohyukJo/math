import Classification.General.BlockGraph
import Classification.General.BlockWeight

/-! Spatial cost of jumps to nonzero parts of later blocks. We check
    the second price at 3b digits, requiring W+3b ≤ P. This avoids
    exponentiation at a whole block length in the finite validator. -/
namespace Classification.General.Block
open Mass OrderedCharge

def lowFactor (z : Weight) (b : Nat) := z.n^(2*(b-1))
def highFactor (z : Weight) (b : Nat) := lowFactor z b + z.q^(2*(b-1))
def Data.lead (D : Data) (b : Nat) := D.W+1-D.k*(b-1)

structure JumpBounds (b : Nat) (D : Data) : Prop where
  floor : D.k*(b-1) ≤ D.W
  room : D.W + 3*b ≤ D.size b
  first : let z := weight b
          D.C*highFactor z b*z.n^(D.lead b) ≤ D.S*lowFactor z b*z.q^(D.lead b)
  next : let z := weight b
         highFactor z b*z.n^(3*b) ≤ lowFactor z b*z.q^(3*b)

def segment (z : Weight) (b n q t : Nat) :=
  sumLevels (fun i => spatial z b n (q+i)) (t+1)

variable {b n q s x u v : Nat} {D : Data} {z : Weight} {δ : Int}

theorem segment_bound (hb : 2 ≤ b) (hz : z.Valid) (fit : q+s < b^n) :
    segment z b n q s * (lowFactor z b)^s ≤ levelMass z b n q * (highFactor z b)^s := by
  induction s with
  | zero =>
    rw [segment, sumLevels, sumLevels, Nat.zero_add, Nat.add_zero, Nat.pow_zero,
      Nat.pow_zero, Nat.mul_one, Nat.mul_one]
    exact spatial_le hb hz fit
  | succ s ih =>
    have old := Nat.mul_le_mul_right (lowFactor z b) (ih (by omega))
    rw [Nat.mul_assoc (segment _ _ _ _ _), ← Nat.pow_succ] at old
    have extra := spatial_price hb hz fit
    have tail := Nat.le_trans extra (Nat.mul_le_mul_left _ (by
      rw [Nat.pow_succ _ s]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left _ (lowFactor z b)) s) :
      (z.q^(2*(b-1)))^(s+1) ≤ (highFactor z b)^s*z.q^(2*(b-1))))
    rw [segment, sumLevels, Nat.add_mul]
    apply Nat.le_trans (Nat.add_le_add old tail)
    unfold highFactor
    rw [Nat.pow_succ _ s, Nat.mul_assoc (levelMass _ _ _ _), ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.le_refl _

theorem JumpBounds.power (h : JumpBounds b D) (s : Nat) :
    let z := weight b
    D.C*highFactor z b^(s+1)*z.n^(D.lead b+3*b*s) ≤
      D.S*lowFactor z b^(s+1)*z.q^(D.lead b+3*b*s) := by
  let z := weight b
  have more := Nat.pow_le_pow_left h.next s
  calc
    _ = (D.C*highFactor z b*z.n^(D.lead b)) * (highFactor z b*z.n^(3*b))^s := by
      rw [Nat.pow_succ (highFactor _ _), Nat.pow_add, Nat.mul_pow, Nat.pow_mul _ (3*b)]
      ac_rfl
    _ ≤ (D.S*lowFactor z b*z.q^(D.lead b)) * (lowFactor z b*z.q^(3*b))^s :=
      Nat.mul_le_mul h.first more
    _ = _ := by
      rw [Nat.pow_succ (lowFactor _ _), Nat.pow_add, Nat.mul_pow, Nat.pow_mul _ (3*b)]
      ac_rfl

theorem JumpBounds.price (h : JumpBounds b D) (hb : 2 ≤ b)
    (fit : q+(s+1) < b^n) :
    let z := weight b
    Quote z (D.C * segment z b n q (s+1)) (D.S * levelMass z b n q)
      (-↑(D.lead b+3*b*s)) := by
  let z := weight b
  let e := D.lead b+3*b*s
  have hz : z.Valid := OrderedCharge.valid hb
  have massBound := segment_bound hb hz fit
  have pos : 0 < lowFactor z b := Nat.pow_pos hz.1
  change Quote z _ _ (-↑e)
  simp only [Quote, Compare, Int.neg_neg, Int.toNat_ofNat,
    Int.toNat_of_nonpos (by omega : -(e : Int) ≤ 0), Nat.pow_zero, Nat.mul_one]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos (n := s+1))
  calc
    _ = D.C*z.n^e*(segment z b n q (s+1)*(lowFactor z b)^(s+1)) := by ac_rfl
    _ ≤ D.C*z.n^e*(levelMass z b n q*(highFactor z b)^(s+1)) :=
      Nat.mul_le_mul_left _ massBound
    _ = D.C*highFactor z b^(s+1)*z.n^e * levelMass z b n q := by ac_rfl
    _ ≤ D.S*lowFactor z b^(s+1)*z.q^e * levelMass z b n q :=
      Nat.mul_le_mul_right _ (h.power s)
    _ = _ := by ac_rfl

theorem JumpBounds.exponent (h : JumpBounds b D) (hb : 2 ≤ b)
    (hx : x < D.size b) (far : s ≠ 0 ∨ D.W ≤ v)
    (step : trial b u x δ = ↑((s+1)*D.size b+v : Nat)) :
    (u : Int)-δ ≤ -↑(D.lead b+3*b*s) := by
  have flat : D.W+3*b*s ≤ s*D.size b+v := by
    by_cases zero : s = 0
    · have := far.resolve_left (fun ne => ne zero)
      simp [zero, this]
    have le := Nat.mul_le_mul_left s h.room
    rw [Nat.mul_add, Nat.mul_comm s (3*b)] at le
    have := Nat.le_mul_of_pos_left D.W (by omega : 0 < s)
    omega
  have digits := digits_power_bound hb (show x < b^D.k from hx)
  rw [Nat.mul_comm (b-1)] at digits
  have floor := h.floor
  rw [trial, Nat.succ_mul] at step
  unfold Data.lead
  omega

end Classification.General.Block
