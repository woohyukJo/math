import Classification.General.PreInnerReset

/-!
Use the penultimate block to turn a linear lag into a bounded one.
A large carry cannot remain open near its endpoint without an
earlier attainment of the final pivot.
-/
namespace Classification.General.PreInner

open Barrier Reverse Projection

variable {b h i j T Y : Nat} {x : Nat → Int} {A p z : Int}

theorem Wide.close (wide : Wide b h) (hb : 128 ≤ b)
    (l : Lag b (h+1) (b^h-b^5) z) : ↑(b^(h+1) : Nat) ≤ z + ↑(h+2 : Nat) := by
  obtain ⟨k,_,space,_,line⟩ := l
  rw [Nat.add_sub_cancel] at space
  have room := (wide.sizes hb).2.2.1
  have first : 128*b^5 ≤ b^6 := by
    have := Nat.mul_le_mul_right (b^5) hb
    rwa [← Nat.pow_succ'] at this
  have pos := Nat.pow_pos (by omega : 0 < b) (n := 5)
  have low := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 5)
  rw [Nat.pow_one] at low
  have short : k ≤ 6 := by
    by_cases far : 7 ≤ k
    · have := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 6 ≤ k-1)
      omega
    omega
  have cost := Nat.mul_le_mul_left (b-1) short
  have large := wide.large
  have final : 128*b^6 ≤ b^7 := by
    have := Nat.mul_le_mul_right (b^6) hb
    rwa [← Nat.pow_succ'] at this
  rw [Nat.mul_sub,show b*b^h=b^(h+1) from Nat.pow_succ'.symm,
    show b*b^5=b^6 from Nat.pow_succ'.symm] at line
  omega

theorem Run.near (R : Run b (h+2) i (b^(h+1)) A x) (band : Band b A)
    (wide : Wide b h) (clock : T = (b-2)*b^h) (space : Y = (b-2)*b^(h+1))
    (start : i ≤ T) (shift : b^5 ≤ j) (short : j ≤ b^5+1)
    (hit : (Y : Int) ≤ x (T+j))
    (under : ∀ t, T+j ≤ t → t ≤ pivot b h → x t < ↑(pivot b (h+1))) :
    ↑(pivot b (h+1)) ≤ x (pivot b h) + ↑(h+2 : Nat) := by
  have hb := band.base
  have hb' : 2 ≤ b := by omega
  have pay := band.margin
  have room := (wide.sizes hb).2.2.1
  have clockEnd : T+b^h = pivot b h := by
    rw [clock,← Nat.succ_mul,show (b-2).succ=b-1 by omega,pivot]
  have stateEnd : Y+b^(h+1) = pivot b (h+1) := by
    rw [space,← Nat.succ_mul,show (b-2).succ=b-1 by omega,pivot]
  have full := width hb' h
  let y := fun t => over T Y x (b^5+t)
  have pos : 0 ≤ y (j-b^5) := by
    unfold y over
    rw [Nat.add_sub_of_le shift]
    omega
  have late : j-b^5 ≤ b^h-b^5 := by omega
  have safe : Safe b (margin b) y (j-b^5) := by
    have := Nat.mul_le_mul_left b (by omega : j-b^5 ≤ 1)
    rw [Nat.mul_one] at this
    unfold Safe
    omega
  have small (t : Nat) (hl : j-b^5 ≤ t) (hu : t ≤ b^h-b^5) :
      y t < ↑(b^(h+1) : Nat) := by
    have := under (T+(b^5+t)) (by omega) (by omega)
    unfold y over
    omega
  have step (t : Nat) (hl : j-b^5 ≤ t) (hu : t < b^h-b^5) (nonneg : 0 ≤ y t) :
      y t + digits b (y t).toNat + margin b - digits b t ≤ y (t+1) := by
    have move := R.matched hb' clock space (t := b^5+t)
      (by omega) (by change T+(b^5+t)<b^(h+1); omega) (by omega)
      nonneg (small t hl (by omega))
    rw [Chart.positive] at move
    have dc := digits_add_power hb' 5 t
    change 0 ≤ over T Y x (b^5+t) at nonneg
    unfold y
    rw [← Nat.add_assoc]
    omega
  have l := (lag (by omega : 11 ≤ b) (Nat.le_refl _) late
    (by rw [Nat.add_sub_cancel]; omega : b^h-b^5 ≤ b^(h+1-1)) pos safe small step).1
  have close := wide.close hb l
  unfold y over at close
  rw [Nat.add_sub_of_le (by omega : b^5 ≤ b^h),clockEnd] at close
  omega

theorem Run.at_pivot (R : Run b (h+2) i (b^(h+1)) A x) (band : Band b A)
    (wide : Wide b h) (clock : T = (b-2)*b^h) (space : Y = (b-2)*b^(h+1))
    (start : i ≤ T) (low : (Y : Int) ≤ x T+↑(error b h)) :
    ∃ s, pivot b h ≤ s ∧ s ≤ pivot b h+3 ∧ ↑(pivot b (h+1)) ≤ x s := by
  have hb := band.base
  have hh := wide.order
  have room := (wide.sizes hb).2.1
  have clockEnd : T+b^h = pivot b h := by
    rw [clock,← Nat.succ_mul,show (b-2).succ=b-1 by omega,pivot]
  obtain ⟨j,hj,hj',reached⟩ := R.relaunch band wide (by omega : 0 < b-2)
    (by omega) clock space start low
  by_cases early : ∃ t, T+j ≤ t ∧ t ≤ pivot b h ∧ ↑(pivot b (h+1)) ≤ x t
  · obtain ⟨t,ht,ht',hit⟩ := early
    exact R.restore band (by omega) (by omega) ht' (by omega) hit
  have before (t : Nat) (l : T+j ≤ t) (d : t ≤ pivot b h) :
      x t < ↑(pivot b (h+1)) := Int.lt_of_not_ge fun e => early ⟨t,l,d,e⟩
  have near := R.near band wide clock space start hj hj' reached before
  by_cases done : ↑(pivot b (h+1)) ≤ x (pivot b h)
  · exact ⟨pivot b h,by omega,by omega,done⟩
  have rise := (R.heal band wide (by omega : 0 < b-1) (by omega)
    (T := pivot b h) (Y := pivot b (h+1)) rfl rfl (by omega) (Nat.zero_le _)
    (by change ↑(pivot b (h+1)) ≤ x (pivot b h)+↑(error b h); omega)).2
  rw [Nat.add_zero] at rise
  have := rise (Int.lt_of_not_ge done)
  exact ⟨pivot b h+1,by omega,by omega,by omega⟩

/-- Strict passage from any delayed trajectory already within linear
error at the cut two ordinary blocks before the deadline. -/
theorem Run.finish (R : Run b (h+2) i (b^(h+1)) A x) (band : Band b A)
    (wide : Wide b h) (stable : StableNonzero b p)
    (phase : ∀ t, i ≤ t → t < b^(h+1) → Chart.Normal b A ⟨t,x t⟩ p)
    (start : i ≤ (b-2)*b^h)
    (low : ↑((b-2)*b^(h+1)) ≤ x ((b-2)*b^h)+↑(error b h)) : False := by
  have hh := wide.order
  have hb := band.base
  have time := Nat.mul_le_mul_right (b^h) (by omega : b-2 ≤ b-1)
  obtain ⟨s,hs,hs',hit⟩ := R.at_pivot band wide rfl rfl start low
  exact R.final band (by omega) stable phase (Nat.le_trans start time) hs hs' hit

end Classification.General.PreInner
