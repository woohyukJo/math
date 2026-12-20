import Nonary.Special
namespace Nonary

theorem largeExp (a : Nat) (ha : 9^40 ≤ a) :
    ∃ Q, 2*Q ≤ 9^a ∧ Comparison 16 (8*a+16) Q := by
  have t := tight a ha
  have t := boostBig (by decide : 2 ≤ 15) (by omega) t
  have t := boostBig (by decide : 3 ≤ 15) (by omega) t
  have t := boostBig (by decide : 4 ≤ 15) (by omega) t
  have t := boostBig (by decide : 5 ≤ 15) (by omega) t
  have t := boostBig (by decide : 6 ≤ 15) (by omega) t
  have t := boostBig (by decide : 7 ≤ 15) (by omega) t
  have t := boostBig (by decide : 8 ≤ 15) (by omega) t
  have t := boostBig (by decide : 9 ≤ 15) (by omega) t
  have t := boostBig (by decide : 10 ≤ 15) (by omega) t
  have t := boostBig (by decide : 11 ≤ 15) (by omega) t
  have t := boostBig (by decide : 12 ≤ 15) (by omega) t
  have t := boostBig (by decide : 13 ≤ 15) (by omega) t
  have t := boostBig (by decide : 14 ≤ 15) (by omega) t
  have t := boostBig (by decide : 15 ≤ 15) (by omega) t
  refine ⟨_,?_,t⟩
  rw [Nat.mul_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 2 ≤ 9))
  rw [← Nat.pow_succ]
  exact powMono (by omega)

theorem expBound (r : Nat) : ∃ Q, Q ≤ 9^(scale r) ∧
    Comparison 9 (8*scale r+16) Q := by
  cases r with
  | zero => exact ⟨9^240,powMono (by change 240 ≤ 800;decide),
      revMono rev9 (by decide) (by decide) (Nat.le_refl _)⟩
  | succ r =>
    have := scaleLower r
    obtain ⟨q,b,h⟩ := largeExp (scale (r+1)) (powMono (by omega : 40 ≤ scale r))
    exact ⟨q,by omega,revMono h (by decide) (Nat.le_refl _) (Nat.le_refl _)⟩

end Nonary
