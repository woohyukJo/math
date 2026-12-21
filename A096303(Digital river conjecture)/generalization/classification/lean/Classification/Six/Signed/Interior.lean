import Classification.Six.Signed.Phase
import Classification.Six.Exit

namespace Classification.Six.Signed

/-- A coefficient-one path bounded strictly below T, including both
    endpoints and every intermediate position. -/
structure Inside (T i x j y : Nat) : Prop where
  path : Six.Path 1 i x j y
  safe : ∀ k z, i≤k → k≤j → Six.Path 1 i x k z → z<T

variable {T i x j y k z : Nat}

private theorem sameEnd (p : Six.Path 1 i x j y) (q : Six.Path 1 i x j z) : y=z := by
  induction p with
  | refl => exact ((fromPath q).same rfl).symm
  | step eq rest ih =>
    cases q with
    | refl => have := rest.order;omega
    | step other next =>
      rw [Nat.add_right_cancel (eq.trans other.symm)] at ih
      exact ih next

theorem Inside.refl (low : x<T) : Inside T i x i x := by
  refine ⟨.refl _ _,?_⟩
  intro k z lo hi q
  rw [(fromPath q).same (by omega)]
  exact low

theorem Inside.push (p : Inside T i x j y) (eq : z+R.s j=y+R.s y+1) (low : z<T) :
    Inside T i x (j+1) z := by
  have path : Six.Path 1 i x (j+1) z := p.path.trans (.step eq (.refl _ _))
  refine ⟨path,?_⟩
  intro k v lo hi q
  by_cases early : k≤j
  · exact p.safe k v lo early q
  rw [show k=j+1 by omega] at q
  rw [sameEnd q path]
  exact low

private theorem splitPath (p : Six.Path 1 i x j y) (lo : i≤k) (hi : k≤j) :
    ∃ z, Six.Path 1 i x k z ∧ Six.Path 1 k z j y := by
  induction p with
  | refl i x =>
    rw [show k=i by omega]
    exact ⟨_,.refl _ _,.refl _ _⟩
  | @step i x v j y eq rest ih =>
    by_cases first : i=k
    · subst k;exact ⟨_,.refl _ _,.step eq rest⟩
    obtain ⟨z,b,r⟩ := ih (by omega) hi
    exact ⟨z,.step eq b,r⟩

theorem Inside.cut (p : Inside T i x j y) (lo : i≤k) (hi : k≤j) :
    ∃ z, Inside T i x k z ∧ Inside T k z j y := by
  obtain ⟨v,left,right⟩ := splitPath p.path lo hi
  exact ⟨v,⟨left,fun t u l r q => p.safe t u l (Nat.le_trans r hi) q⟩,
    ⟨right,fun t u l r q => p.safe t u (Nat.le_trans lo l) r (left.trans q)⟩⟩

/-- Reaching the diagonal would force a crossing by T, contradicting
    safety. Thus every input strictly lags behind its clock. -/
theorem Inside.lag (p : Inside T i x T y) (tag : Tagged 1 1 0 i x) (div : 36 ∣ T) :
    Lag i x T y ∧ 0<i := by
  have behind (t v : Nat) (time : t≤T) (q : Six.Path 1 i x t v) : v<t := by
    by_cases done : v<t
    · exact done
    obtain ⟨j,z,lim,high,r⟩ := Six.exit (by unfold Mode;decide) (q.tag tag)
      div time (by omega)
    have := p.safe j z (Nat.le_trans q.order r.order) lim (q.trans r)
    omega
  have go (t v : Nat) (r : Six.Path 1 t v T y) :
      Six.Path 1 i x t v → Lag i x t v → Lag i x T y := by
    induction r with
    | refl => exact fun _ l => l
    | @step t v w j z eq rest ih =>
      intro q l
      apply ih p div behind (q.trans (.step eq (.refl _ _)))
      apply Lag.step l (behind t v (by have := rest.order;omega) q) (Nat.le_of_eq eq)
      have := residue t
      have := residue v
      unfold Six.phase;omega
  have := behind i x p.path.order (.refl _ _)
  exact ⟨go i x p.path (.refl _ _) (.start tag),by omega⟩

end Classification.Six.Signed
