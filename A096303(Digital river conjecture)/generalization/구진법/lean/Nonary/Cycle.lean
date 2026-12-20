import Nonary.Period
namespace Nonary

theorem tailCost (i : Nat) (l : 6552≤i) (h : i<6561) : 24 ≤ s i := by
  have c := s_compl 4 i h
  have := s_le_self (9^4-1-i)
  omega

theorem cycle192 : Cycle 192 843 6561 := by
  intro c
  by_cases high : 18 < c
  · refine ⟨fun _ x => x ≤ 192, fun _ _ _ _ h => h,
      fun _ _ _ _ h => by omega,fun _ h => h,?_⟩
    intro i _ _ x hx
    have := smallDigit (x := x) (by omega)
    unfold F
    omega
  obtain ⟨f,l,r,b⟩ := env0
  rw [Nat.zero_add] at r
  have a (i : Nat) (hi : i ≤ 6552) : 246 ≤ f i ∧ f i ≤ 819 := by
    by_cases h : i=6552
    · rw [h,r];decide
    have := b i (by omega) (by omega)
    omega
  refine ⟨fun i x => if i ≤ 6552 then allowed (f i) c i x else x ≤ 192+6*(6561-i),
    ?_,?_,?_,?_⟩
  · intro i _ _ x hx
    split
    · exact .inl hx
    omega
  · intro i _ hi x hx
    split at hx
    next h =>
      have := a i h
      unfold allowed at hx
      omega
    omega
  · intro x hx
    simp at hx
    exact hx
  intro i hi hu x hx
  by_cases early : i < 6552
  · rw [if_pos (by omega : i ≤ 6552)] at hx
    rw [if_pos (by omega : i+1 ≤ 6552)]
    exact forwardStep (a i (by omega)).1 (a (i+1) early).1 (by omega)
      (a i (by omega)).2 (b i hi early).2.2 hx
  rw [if_neg (by omega : ¬i+1 ≤ 6552)]
  have h : x ≤ 192+6*(6561-i)+c := by
    split at hx
    next t =>
      rw [show i=6552 by omega,r] at hx
      unfold allowed at hx
      omega
    omega
  have := smallDigit (x := x) (by omega)
  have := tailCost i (by omega) hu
  unfold F
  omega

theorem late192 : Late 192 843 6561 := lateCycle (p := 4) cycle192 0
end Nonary
