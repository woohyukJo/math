import ZeroCycle.Short.Periodic
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem lowInclusive {x u : Nat} (hu : 1 ≤ u) (hx : x ≤ b^u) : R.s x ≤ D*u := by
  by_cases h : x=b^u
  · rw [h,R.powSum]
    exact Nat.mul_pos R.dPos hu
  exact R.lowDigits _ _ (by omega)

theorem closeCycle {H u j : Nat} (h : R.Fwd H (b^u)) (hu : 1 ≤ u)
    (hj : 2*u+1 ≤ j) : R.Cycle H (b^u) (b^j) true := by
  intro c
  obtain ⟨f,hf⟩ := h c
  let N := b^j
  refine ⟨fun i x => f i x ∧ x ≤ H+(N-i),?_,?_,?_,?_⟩
  · exact fun i _ x hx => ⟨(hf i (Nat.zero_le i)).1 x hx,by omega⟩
  · exact fun i _ x hx => (hf i (Nat.zero_le i)).2.1 x hx.1
  · intro x hx
    have := hx.2
    unfold N at *
    omega
  intro i e x hx el y eq
  have l := hf i (by omega)
  have d := l.2.1 x hx.1
  have t := l.2.2 x hx.1 el y eq
  refine ⟨t,?_⟩
  have a := (hf (i+1) (by omega)).2.1 _ t
  by_cases late : N-1-i ≤ b^u
  · have z := R.lowInclusive hu late
    have k := R.lowInclusive hu d
    have w := R.complement j i e
    have := hx.2
    have pos := R.dPos
    have p := Nat.mul_le_mul_left D hj
    rw [Nat.mul_succ,Nat.mul_left_comm D 2] at p
    unfold F N at *
    omega
  omega

theorem liftFwd (H P U a j : Nat) (ha : H+D*a*b^j < b^a)
    (hh : D*a ≤ P) (hq : U < b^a) (h : R.Cycle P U (b^j) true) :
    R.Fwd H (b^a+U) := by
  intro c
  obtain ⟨f,hf⟩ := R.lateCycle h c
  let N := b^j
  refine ⟨fun i x => if i<N then x≤H+D*a*i else x<b^a ∨ f i (x-b^a),?_⟩
  intro i _
  dsimp only
  change H+D*a*N<b^a at ha
  by_cases hi : i<N
  · have t := Nat.mul_le_mul_left (D*a) hi
    rw [Nat.mul_succ] at t
    refine ⟨?_,?_,?_⟩
    · intro x hx
      rw [if_pos hi];omega
    · intro x hx
      rw [if_pos hi] at hx
      omega
    intro x hx el y eq
    rw [if_pos hi] at hx
    have d := R.lowDigits a x (by omega)
    unfold F at eq
    split
    · rw [Nat.mul_succ]; omega
    exact Or.inl (by omega)
  have t := hf i (by omega)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [if_neg hi];exact .inl (by omega)
  · intro x hx
    rw [if_neg hi] at hx
    rcases hx with l|r
    · omega
    have := t.2.1 _ r
    omega
  intro x hx el y eq
  rw [if_neg hi] at hx
  rw [if_neg (by omega : ¬i+1<N)]
  by_cases sm : x<b^a
  · have := R.lowDigits a x sm
    apply Or.inr
    apply (hf (i+1) (by omega)).1
    unfold F at eq
    omega
  by_cases done : y<b^a
  · exact .inl done
  have r := hx.resolve_left sm
  have z := t.2.1 _ r
  have e := R.prefixSum 1 a (x-b^a) (by omega)
  rw [Nat.one_mul,R.small 1 R.nontriv,show b^a+(x-b^a)=x by omega] at e
  apply Or.inr
  apply t.2.2 _ r _ _ (by unfold F at *;omega)
  intro _
  obtain ⟨m,z⟩ := el rfl
  obtain ⟨n,u⟩ := R.powPhase a
  exact ⟨m-n,by rw [Int.mul_sub];omega⟩

end ZeroCycle.Short.Radix
