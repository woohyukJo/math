import Classification.General.LongCell
import Classification.General.SeedLate

/-! Convert a drop at the shifted third-digit cut into a bound for
the rest of the path. The original height is only required to be
below the seven-digit boundary at inputs, allowing a tentative hit. -/
namespace Classification.General.SeedEval

open Projection UnitTurn UnitEval

variable {b lo hi : Nat} {d p : Int} {x : Nat → Nat}

theorem pivot (hb : 43 ≤ b) (cost : d ≤ 1)
    (live : b^6+b^3 ≤ hi) (stop : hi ≤ b^7)
    (seg : BeforeTop b d (b^7) (b^6+b^3) hi x)
    (phase : PortionPhase b d (b^6+b^3) hi x p)
    (low : x (b^6+b^3) ≤ b^6+floor b)
    (late : Late b d ((2:Int)^(b^6)*p) b) : x hi ≤ 2*b^6 := by
  have base : 2 ≤ b := by omega
  by_cases hit : b^6 ≤ x hi
  · have fresh (t : Nat) (l : b^6+b^3 ≤ t) (u : t < hi) (h : x t < b^6) :
        x (t+1) ≤ b^6+floor b := by
      have := seg.portion.growth base l u h
      unfold floor
      omega
    obtain ⟨i,l,u,entry,above⟩ := last_entry live low fresh hit
    have run := CutGap.translate (q:=1) (h:=7) base (by decide)
      (seg.portion.restrict l (Nat.le_refl hi)) (by rw [Nat.one_mul]; change b^6 ≤ i; omega) stop
      (by rw [Nat.one_mul]; exact above) (fun t lt ut => seg.below _ (by omega) ut)
    rw [Nat.one_mul] at run
    have norm := (phase.restrict l (Nat.le_refl hi)).matched (by omega : b^6 ≤ i)
      (by omega) above
    have small : cut (b^6) x (i-b^6) ≤ floor b := by
      rw [cut,Nat.add_sub_of_le (by omega : b^6 ≤ i)]
      omega
    have est := late (by rw [show b*b^2=b^3 from (Nat.pow_succ' (n:=2)).symm]; omega : b*b^2 ≤ i-b^6) (by omega : i-b^6 ≤ hi-b^6)
      (.inl small) run norm
    rw [cut,Nat.add_sub_of_le (by omega : b^6 ≤ hi)] at est
    have := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 5 ≤ 6)
    omega
  omega

theorem long_end (test : Long.passed = true) (base : b = 127) (cost : d = -2)
    (live : b^3 ≤ hi) (stop : hi ≤ b^7)
    (seg : BeforeTop b d (b^7) (b^3) hi x) (phase : PortionPhase b d (b^3) hi x p)
    (atThree : x (b^3) = 2030022) (late : Late b d ((2:Int)^(b^6)*p) b) :
    x hi ≤ 2*b^6 := by
  subst b d
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨order,entry⟩ := Long.long test live seg.portion atThree big
  exact Nat.not_le_of_gt big (pivot (by decide : 43 ≤ 127) (by decide : (-2:Int) ≤ 1)
    order stop ⟨seg.portion.restrict (Nat.le_add_left _ _) (Nat.le_refl _),
      fun _ l u => seg.below _ (Nat.le_trans (Nat.le_add_left _ _) l) u⟩
    (phase.restrict (Nat.le_add_left _ _) (Nat.le_refl _)) entry late)

end Classification.General.SeedEval
