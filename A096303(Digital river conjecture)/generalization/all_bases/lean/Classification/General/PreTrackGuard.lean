import Classification.General.PreTrackSize

/-! MeshTracking arithmetic. The gap is b²+r−1 at a price
difference r in [1,b]. The longer warm-up permits a single reverse
radius for all orders, including a signed start at the origin. -/
namespace Classification.General.PreTrack

variable {b a g q t l u v : Nat}

namespace Price
variable (h : Price b g a)
include h

theorem hb : 2 ≤ b := Nat.le_trans (by decide) h.base

theorem cost : 7 ≤ a := by have := h.low; have := h.raise; omega

theorem width : b^2 ≤ gap b a g ∧ gap b a g ≤ b^2+b := by
  unfold gap
  have := h.cap
  omega

theorem square : 128*b ≤ b^2 := by
  rw [Nat.pow_two]
  exact Nat.mul_le_mul_right _ h.base

theorem digit : digits b (gap b a g) = a-g := by
  have := h.base
  have := h.raise
  have := h.cap
  have := h.square
  have inc := digits_prefix h.hb 1 2 (a-g-1) (by omega)
  rw [Nat.one_mul,digits_small h.hb 1 (by omega),
    digits_small h.hb (a-g-1) (by omega)] at inc
  rw [gap,inc]
  omega

theorem small : gap b a g < b^3 := by
  have := h.width
  have := h.base
  have := h.square
  have := Nat.mul_le_mul_right (b^2) h.base
  rw [Nat.pow_succ']
  omega

theorem warmUp : 1 ≤ warm b ∧ warm b < b := by
  have := h.base
  unfold warm
  omega

theorem extent : 16*((meshExtra b+24)*b) ≤ 3*b^2 ∧
    16*((b-1)*(meshExtra b+24)) ≤ 3*b^2 := by
  have bound := Nat.mul_le_mul_right b (mesh_small h.base)
  rw [Nat.mul_assoc 16,Nat.mul_assoc 3,← Nat.pow_two] at bound
  have smaller := Nat.mul_le_mul_left (meshExtra b+24) (Nat.sub_le b 1)
  rw [Nat.mul_comm _ (meshExtra b+24)]
  omega

/-- Even a full warm-up starting at clock zero cannot push the
short witness up to the gap threshold. -/
theorem launch : (b-1)*(meshExtra b+24)+g+warm b*(2*(b-1)+g) < b^2 := by
  have hb := h.base
  have hi := h.high
  have := h.square
  have := h.extent
  have l := Nat.mul_le_mul_right (2*(b-1)+g) (by unfold warm; omega : 10*warm b ≤ 3*b)
  have r := Nat.mul_le_mul_left b (by omega : 2*(2*(b-1)+g) ≤ 5*b)
  rw [Nat.mul_assoc 10,Nat.mul_assoc 3] at l
  rw [Nat.mul_left_comm b 2,Nat.mul_left_comm b 5,← Nat.pow_two] at r
  omega

/-- A negative input consumes three quarters of the order budget
during the initial warm-up. The cumulative amount exceeds the
entire reverse radius. -/
theorem consume (hq : 24 ≤ q) :
    4*radius b q < 3*(((b-1)*q)*warm b) := by
  have hb := h.base
  have sq := h.square
  have one := Nat.mul_le_mul_left (b-1) hq
  have short := Nat.mul_le_mul_left (b-1) (by unfold warm; omega : 3*b ≤ 10*warm b+9)
  rw [Nat.mul_left_comm (b-1) 3,Nat.sub_mul,Nat.one_mul,← Nat.pow_two,
    Nat.mul_add,Nat.mul_left_comm (b-1) 10] at short
  have wide := Nat.mul_le_mul_right (warm b) one
  rw [Nat.mul_comm (b-1) 24,Nat.mul_assoc 24] at wide
  have length := Nat.mul_le_mul_left ((b-1)*q) (by unfold warm; omega : 8 ≤ warm b)
  unfold radius floor
  omega

theorem earlyCost (hq : 24 ≤ q) (ht : t < warm b) (small : v ≤ radius b q) :
    4*(digits b v+1+digits b t)+3*((b-1)*q) ≤ 4*((b-1)*q+a) := by
  have pay := short_digits h.base hq small
  have := Nat.mul_le_mul_left (b-1) hq
  have := h.base
  have := h.warmUp
  rw [digits_small h.hb t (by omega)]
  omega

theorem fast_entry : (b-1)*(meshExtra b+24)+g+1+(meshExtra b+30)*b ≤ gap b a g := by
  have := h.high
  have := h.width
  have := h.base
  have := h.square
  have scale := h.extent
  rw [Nat.add_mul (meshExtra b) 24] at scale
  rw [Nat.add_mul]
  omega

/-- Discount the units digit from the mesh clock. -/
theorem timeCost (span : 2*l+2 ≤ b) (time : t < l*b^(meshExtra b+23)) :
    digits b t ≤ (b-1)*(meshExtra b+24) ∧
    digits b t+1+(b/2+7+(b-1-t%b)) ≤ (b-1)*(meshExtra b+24)+a := by
  have hb := h.hb
  have := h.cost
  have cap : t/b < l*b^(meshExtra b+22) := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
    rwa [Nat.mul_assoc,← Nat.pow_succ]
  have high : t/b/b^(meshExtra b+22) < l :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < b))).mpr cap
  have split := TerminatingLimit.digits_split hb (t/b) (meshExtra b+22)
  have small := digits_power_bound hb (Nat.mod_lt (t/b) (Nat.pow_pos (n:=(meshExtra b+22)) (by omega : 0 < b)))
  have := Nat.mod_lt t (by omega : 0 < b)
  rw [digits_eq hb,split,digits_small hb (t/b/b^(meshExtra b+22)) (by omega)]
  simp only [Nat.mul_add (b-1) (meshExtra b)] at small ⊢
  omega

end Price
end Classification.General.PreTrack
