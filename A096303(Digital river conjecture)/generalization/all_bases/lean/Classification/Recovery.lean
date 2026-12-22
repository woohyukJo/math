import Classification.Sharp

namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)
local notation "b" => R.b
local notation "D" => R.D

theorem smallDigits (h y : Nat) (hh : 40≤h) (hy : y≤2*(D*h)) :
    8*R.s y≤D*h := by
  have g := Reverse.growth R (h/8) (by omega)
  have := Nat.mul_le_mul_right h R.maxD
  have e := Nat.mul_le_mul_left 8 (R.lowDigits (h/8) y (by omega))
  rw [Nat.mul_left_comm 8 D] at e
  exact Nat.le_trans e (Nat.mul_le_mul_left D (by omega))

/-- If the distance is negative, the next assigned row always
    advances. This statement makes no assumption on the clock digits. -/
theorem negAdvance {h a u i r : Nat} {w : Int}
    (s : Setup R h a u) (hi : i<b^h) (p : Run R h a u i r w) (neg : w<0) :
    Run R h a u (i+1) r (trial R h a i w) := by
  apply Run.advance p (safe R s.large (fits R s) s.init p hi).1
  have := fits R s
  rw [trial,if_neg (by omega)]
  omega

/-- Near a sparse clock prefix a negative input reaches a nonnegative
    value within two steps. A second step, when needed, gives a
    checkpoint of height at least H/4. -/
theorem recoverTwo : ∃ T, ∀ h≥T, ∀ a u i r w, Setup R h a u → i+1<b^h →
    Run R h a u i r w → w<0 →
    8*(R.s (i+1)+R.s (i+2)+2)≤D*h →
    (∃ z, Run R h a u (i+1) r z ∧ 0≤z) ∨
    (∃ z, Run R h a u (i+2) r z ∧ (D*h:Nat)≤4*z) := by
  obtain ⟨T,g⟩ := Reverse.signed R 1
  refine ⟨T+40,?_⟩
  intro h hh a u i r w s hi path neg costs
  obtain ⟨E,lim,m⟩ := g h (by omega)
  rw [Nat.pow_one] at lim
  have := Nat.mul_le_mul_right E R.large
  have low := m a u i r w (fits R s) s.init (by omega) path
  have t := smallDigits R h (-1-w).toNat (by omega) (by omega)
  let z := trial R h a i w
  have zrun : Run R h a u (i+1) r z := negAdvance R s (by omega) path neg
  by_cases pos : 0≤z
  · exact .inl ⟨z,zrun,pos⟩
  have eq : z=w+(D*h:Nat)+a-R.s (-1-w).toNat-R.s (i+1) := by
    unfold z;rw [trial,if_neg (by omega)]
  have t' := smallDigits R h (-1-z).toNat (by omega) (by omega)
  refine .inr ⟨_,negAdvance R s hi zrun (by omega),?_⟩
  rw [trial,if_neg pos,show i+1+1=i+2 from rfl]
  omega

end Classification.Clock
