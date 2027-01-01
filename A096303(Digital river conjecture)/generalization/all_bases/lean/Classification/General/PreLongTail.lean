import Classification.General.PreLongExcess

/-! First-hit delay and the linear upper bound after a reset. -/
namespace Classification.General.PreLong

open Physical.Pre Matched
variable {b H k K g L n i s t u v P : Nat} {c A p : Int} {allow : Int → Prop}
    {x : Nat → Nat} {X : Nat → Nat → Nat}

namespace Plan
variable (plan : Plan b H g K c allow)
include plan

theorem sizes (hi : 1 ≤ i) (fit : i+2 ≤ span g c) :
    budget b i < b-4 ∧ 3 ≤ budget b i ∧ delay (span g c) i < b ∧
    2 ≤ goal b i ∧ goal b i < b ∧ 20+3*b < 10*goal b i ∧
    coefficient g i ≤ ↑b := by
  have := plan.src.base
  have := plan.src.span
  have := plan.src.high
  unfold budget delay goal coefficient
  unfold span at *
  omega

theorem early_hit (hi : 1 ≤ i) (fit : i+2 ≤ span g c)
    (word : Outer.Word b H L (coefficient g i) allow x)
    (init : x s ≤ budget b i*b^H) (start : s ≤ t) (endAt : t ≤ b^H)
    (hit : pivotHeight b H ≤ x t) :
    delay (span g c) i*b^(H-1) < t := by
  have hb := plan.src.base
  have big := plan.room.large
  have small : x s < pivotHeight b H := Nat.lt_of_le_of_lt init
    (Nat.mul_lt_mul_of_pos_right (plan.sizes hi fit).1 (Nat.pow_pos (by omega)))
  obtain ⟨j,l,u,reach,prior⟩ := WidePrice.crossing start small hit
  have stop := Nat.le_trans u endAt
  obtain ⟨p,ok,phase⟩ := word.phase
  obtain ⟨lifted,tag⟩ := PreShort.lift (by omega : 2 ≤ b) (by omega : 1 ≤ b-4) (by omega)
    l stop ⟨ordinary word stop prior,prior⟩ (phase.restrict (Nat.zero_le _) stop) reach
  rw [show b-(b-4)=4 by omega] at lifted tag
  apply Nat.lt_of_not_ge
  intro e
  have out : PreObserve.Exclusion b (coefficient g i-4) allow 0
      (delay (span g c) i) (4+budget b i) (H-1) := by
    intro _ _ _ _ _ _ h
    exact plan.deny i hi fit h
  unfold PreObserve.Exclusion at out
  rw [show H-1+2=H+1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ H)] at out
  apply out lifted ok tag (by rw [Nat.zero_mul]; omega) (by omega)
  rw [Nat.add_mul]
  exact Nat.add_le_add_left init _

theorem tail (hi : 1 ≤ i) (fit : i+2 ≤ span g c)
    (word : Outer.Word b H L (coefficient g i) allow x)
    (time : delay (span g c) i*b^(H-1) ≤ s) (init : x s ≤ b^H)
    (hl : s ≤ t) (hu : t ≤ b^H) :
    x t ≤ b^H+K*(loss b H+1) ∧ x t < pivotHeight b H := by
  have hb := plan.src.base
  have hb' : 2 ≤ b := by omega
  have big := plan.room.large
  have tall := plan.room.tall
  have small := plan.room.fit
  have range := plan.sizes hi fit
  have jump := plan.room.increment range.2.2.2.2.2.2
  let T := delay (span g c) i*b^(H-1)
  change T ≤ s at time
  obtain ⟨p,ok,phase⟩ := word.phase
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases low : x t < b^H
    · omega
    have prior (r : Nat) (h : s ≤ r) (e : r < t) : x r < pivotHeight b H :=
      (ih r e h (by omega)).2
    have path := ordinary word hu prior
    have top : BeforeTop b (coefficient g i) (b^(H+1)) s t x :=
      ⟨path,fun j l u => Nat.lt_of_lt_of_le (prior j l u) (space hb _)⟩
    obtain ⟨w,l,u,entry,above⟩ := top.excess_start hb' (Nat.le_refl _) hl (Nat.le_refl _)
      (show x s ≤ b^H+loss b H by omega) jump (by omega)
    have clock (j : Nat) (h : w ≤ j) (e : j < t) :
        digits b j = digits b T+digits b (j-T) :=
      PreShort.top_digit hb' (by omega) range.2.2.1 (by change T ≤ j; omega) (by omega)
    have pos (j : Nat) (h : w ≤ j) (e : j < t) :
        digits b (x j) = digits b (b^H)+digits b (x j-b^H) := by
      have d := state hb (by omega : 1 < b) (j := x j)
        (by rw [Nat.one_mul]; exact above j h (by omega)) (prior j (by omega) e)
      rwa [Nat.one_mul] at d
    obtain ⟨run,tag⟩ := WidePrice.strip hb' (path.restrict l (Nat.le_refl _))
      (phase.restrict (Nat.zero_le w) hu) (by omega : T ≤ w) (by omega) above clock pos
    have fee : Matched.coefficient b (coefficient g i) T (b^H) ≤ c-1 := by
      rw [plan.shift_price range.2.2.1 (by omega : 1 < b) rfl (Nat.one_mul _).symm]
      have := plan.src.below
      unfold coefficient delay
      unfold span at *
      omega
    have label := plan.src.rot (H-1) (by omega) T (Nat.dvd_mul_left _ _) p ok
    have bound := plan.src.peak fee (by omega : w-T ≤ t-T) run label tag
    rw [drop_eval _ _ (by omega : T ≤ t),drop_eval _ _ (by omega : T ≤ w)] at bound
    have := Nat.mul_le_mul_left K (by omega : x w-b^H+1 ≤ loss b H+1)
    omega

end Plan
end Classification.General.PreLong
