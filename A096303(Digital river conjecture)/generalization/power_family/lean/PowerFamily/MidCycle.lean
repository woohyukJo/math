import PowerFamily.FwdBounds
import PowerFamily.Boost
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem highWindow {n i : Nat} (hn : 12≤n) (hi : i<b^n)
    (l : 2*(b^n-1-i)< b^6+2*R.B) : 6*D+2 ≤ R.s i := by
  let t := b^n-1-i
  have d := R.low
  have q := R.base
  have g := R.pow_pos 5
  have u : 2*R.B<b^5 := R.double (by decide : 3<5)
  have m : (b-2)*b^5+2*b^5=b^6 := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2≤b),
      Nat.mul_comm,← Nat.pow_succ]
  have a := Nat.mul_le_mul_right (b^5) R.large
  rw [Nat.pow_succ b 5,Nat.mul_comm (b^5)] at m l
  have st : t/b^5<b-2 := (Nat.div_lt_iff_lt_mul g).mpr (by unfold t;omega)
  have z := R.splitDigit t 5
  rw [R.small (t/b^5) (by omega)] at z
  have r := R.lowDigits 5 _ (Nat.mod_lt t g)
  have c := R.complement n i hi
  change R.s t+_=D*n at c
  have := Nat.mul_le_mul_left D hn
  omega

theorem midBound {x : Nat} (hx : x≤b^6+2*R.B) : R.s x ≤ 6*D := by
  by_cases h : x<b^6
  · have := R.lowDigits _ _ h;omega
  have t : 2*R.B<b^4 := R.double (by decide : 3<4)
  have e := R.prefixSum 1 6 (x-b^6) (by have := R.pow_mono (by decide : 4≤6);omega)
  rw [Nat.one_mul,Nat.add_sub_of_le (by omega : b^6≤x),R.small 1 R.nontriv] at e
  have := R.lowDigits 4 (x-b^6) (by omega)
  have := R.low
  omega

theorem midCycle : R.Cycle (b^3) (b^6+2*R.B) (b^12) false := by
  intro c
  obtain ⟨f,hf⟩ := R.midFwd c
  have l := R.pow_mono (by decide : 3≤5)
  refine ⟨fun i x => f i x ∧ x≤b^3+2*(b^12-i),?_,?_,?_,?_⟩
  · exact fun i _ x hx => ⟨(hf i (by omega)).1 _ (by omega),by omega⟩
  · exact fun i _ x hx => (hf i (by omega)).2.1 _ hx.1
  · intro x hx;have := hx.2;omega
  intro i hi x hx el y eq
  have m := hf i (by omega)
  have t := m.2.2 _ hx.1 el y eq
  refine ⟨t,?_⟩
  have u := (hf (i+1) (by omega)).2.1 _ t
  have s1 := R.midBound (m.2.1 _ hx.1)
  by_cases last : 2*(b^12-1-i)< b^6+2*R.B
  · have := R.highWindow (by decide : 12≤12) hi last
    have := hx.2
    unfold F at eq
    omega
  omega

theorem midLate : R.Late (b^3) (b^6+2*R.B) (b^12) := R.lateCycle R.midCycle 0

end PowerFamily.Radix
