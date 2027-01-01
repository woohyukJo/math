import Classification.General.PreInnerPivot

/-!
At the last two aligned cuts a deficit of linear size decreases by
at least the order per step, on every fixed bounded interval. At the
earlier cut this changes a linear shift into a constant one.
-/
namespace Classification.General.PreInner

open Barrier Reverse Projection

variable {b h i t j T Y a : Nat} {x : Nat → Int} {A : Int}

def error (b h : Nat) := b^3*(h+2)

structure Wide (b h : Nat) : Prop where
  order : 24 ≤ h
  large : b^7 ≤ h+2
  tiny : error b h < b^((h+2)/4)

theorem eventual_wide (hb : 2 ≤ b) : ∃ N, ∀ h ≥ N, Wide b h := by
  obtain ⟨k,hk⟩ := affine_pow hb (b^3*4) (b^3*4)
  refine ⟨4*k+b^7+24, ?_⟩
  intro h hh
  have big := hk ((h+2)/4) (by omega)
  refine ⟨by omega, by omega, Nat.lt_of_le_of_lt ?_ big⟩
  rw [error,Nat.mul_assoc,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Wide.sizes (wide : Wide b h) (hb : 128 ≤ b) :
    7*(b-1) ≤ h+2 ∧ h+2 ≤ error b h ∧ b^5+1 < b^h ∧ error b h < b^(h+1) := by
  have hl := wide.large
  have n := wide.order
  have sm := wide.tiny
  have big := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 3 ≤ 7)
  have cost := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 3)
  rw [Nat.pow_two] at cost
  have grow := Nat.mul_le_mul_right b hb
  have le := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 7 ≤ h)
  have last := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : (h+2)/4 ≤ h+1)
  have m : b^5 < b^6 := Nat.pow_lt_pow_succ (by omega)
  have m' : b^6 < b^7 := Nat.pow_lt_pow_succ (by omega)
  exact ⟨by omega,Nat.le_mul_of_pos_left _ (by omega : 0 < b^3),by omega,by omega⟩

/-- A deficit below a simple multiple has all the high complementary
digits available for its next step. At or above the multiple, the
short-clock digit bill bounds a fresh deficit. -/
theorem Run.heal (R : Run b (h+2) i (b^(h+1)) A x) (band : Band b A) (wide : Wide b h)
    (ha : 0 < a) (hab : a < b) (clock : T = a*b^h) (space : Y = a*b^(h+1))
    (start : i ≤ T) (time : j ≤ b^5)
    (low : (Y : Int) ≤ x (T+j)+↑(error b h)) :
    (↑Y ≤ x (T+j) → ↑Y ≤ x (T+j+1)+↑(h+2 : Nat)) ∧
    (x (T+j) < ↑Y → x (T+j)+↑(h+2 : Nat) ≤ x (T+j+1)) := by
  have hb := band.base
  have hb' : 2 ≤ b := by omega
  have pay := band.margin
  have hh := wide.order
  obtain ⟨tiny,_,room,fit⟩ := wide.sizes hb
  have large := Nat.le_mul_of_pos_left (b^(h+1)) ha
  rw [← space] at large
  have timeCap : T+b^h ≤ b^(h+1) := by
    rw [clock,← Nat.succ_mul,Nat.pow_succ']
    exact Nat.mul_le_mul_right _ hab
  have pos : 0 ≤ x (T+j) := by omega
  have st := R.step (T+j) (by omega) (by omega)
  rw [Chart.raw, if_pos pos, Chart.positive] at st
  dsimp only at st
  have short : j < b^6 := by
    have : b^5 < b^6 := Nat.pow_lt_pow_succ hb'
    omega
  have d := digits_power_bound hb' short
  have clockCost : digits b (T+j) = a+digits b j := by
    rw [clock,digits_prefix hb' _ _ _ (by omega),digits_small hb' _ hab]
  constructor
  · intro before
    omega
  intro below
  let z := Y-1-(x (T+j)).toNat
  have near : z < error b h := by unfold z; omega
  have cost := digits_power_bound hb' (Nat.lt_trans near wide.tiny)
  have exactSum := digits_before_boundary hb' ha (h+1) z (by omega)
  rw [← space, show Y-1-z = (x (T+j)).toNat by unfold z; omega,
    digits_small hb' (a-1) (by omega)] at exactSum
  have le := Nat.mul_le_mul_left (b-1) (by omega : 4*((h+2)/4) ≤ h+2)
  rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_two] at le
  have high := Nat.mul_le_mul_left (b-1) hh
  have high' := Nat.mul_le_mul_right h (by omega : 127 ≤ b-1)
  rw [Nat.mul_succ] at exactSum
  omega

theorem Run.relaunch (R : Run b (h+2) i (b^(h+1)) A x) (band : Band b A)
    (wide : Wide b h) (ha : 0 < a) (hab : a < b)
    (clock : T = a*b^h) (space : Y = a*b^(h+1)) (start : i ≤ T)
    (low : (Y : Int) ≤ x T+↑(error b h)) :
    ∃ j, b^5 ≤ j ∧ j ≤ b^5+1 ∧ (Y : Int) ≤ x (T+j) := by
  have hb := band.base
  have le := (wide.sizes hb).2.1
  have line (j : Nat) (hj : j ≤ b^5) :
      (Y : Int) ≤ x (T+j) + ↑(h+2 : Nat) ∨
      ↑Y + ↑(j*(h+2)) ≤ x (T+j) + ↑(error b h) := by
    induction j with
    | zero => right; simpa using low
    | succ j ih =>
      have prev := ih (by omega)
      have bounds := R.heal band wide ha hab clock space start (j := j) (by omega) (by omega)
      rw [show T+j.succ=T+j+1 by omega, Nat.succ_mul]
      by_cases high : ↑Y ≤ x (T+j)
      · exact .inl (bounds.1 high)
      have := bounds.2 (Int.lt_of_not_ge high)
      omega
  have fin := line (b^5) (Nat.le_refl _)
  have en : error b h ≤ b^5*(h+2) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5))
  by_cases hit : ↑Y ≤ x (T+b^5)
  · exact ⟨b^5,by omega,by omega,hit⟩
  have e := (R.heal band wide ha hab clock space start (Nat.le_refl _) (by omega)).2
    (Int.lt_of_not_ge hit)
  exact ⟨b^5+1,by omega,by omega,by rw [← Nat.add_assoc]; omega⟩

end Classification.General.PreInner
