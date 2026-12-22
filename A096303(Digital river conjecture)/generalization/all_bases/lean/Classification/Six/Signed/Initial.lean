import Classification.Six.Signed.Path

namespace Classification.Six.Signed

/-- In the first W(K) steps the clock has a long prefix of fives.
    The digit sum of any state still under consideration is smaller. -/
private theorem contract {K e t : Nat} {y : Int} (big : 1294≤K) (he : e≤1)
    (lo : U K≤t+W K) (hi : t<U K) (small : y.natAbs≤W K)
    (outside : ¬ (-(K:Int)≤2*y ∧ y<(K:Int))) :
    (step K e 0 (t+1) y).natAbs<y.natAbs := by
  have digits (x : Nat) (le : x≤W K) : R.s x≤5*(K/25) :=
    R.lowInclusive (u:=K/25) (by omega) le
  have clock : R.s (U K-1-t)+R.s t=5*(K/10) := R.complement (K/10) t hi
  have high := digits (U K-1-t) (by omega)
  have shifted : R.s (t+e)≤5*(K/10) :=
    R.lowInclusive (u:=K/10) (by omega) (by change t+e≤U K;omega)
  rw [step,Nat.add_sub_cancel]
  split
  · have := digits y.toNat (by omega)
    omega
  have := digits (-1-y).toNat (by omega)
  omega

theorem initial {K e : Nat} {y : Int} (big : 1294≤K) (he : e≤1) (low : y.natAbs≤W K) :
    ∃ t z, 6^(K/10-1)≤t ∧ t≤U K ∧ -(K:Int)≤2*z ∧ z<(K:Int) ∧
      Path K e 0 (U K) y t z := by
  have size : 6^(K/10-1)+W K≤U K := by
    have sm : W K≤6^(K/10-1) := R.pow_mono (by omega : K/25≤K/10-1)
    have : 2*6^(K/10-1)<U K := R.double (by omega : K/10-1<K/10)
    omega
  have pos : 0<6^(K/10-1) := R.pow_pos _
  suffices go : ∀ n t (v : Int), t≤U K → U K+n≤t+W K → v.natAbs≤n →
      ∃ j z, 6^(K/10-1)≤j ∧ j≤U K ∧ -(K:Int)≤2*z ∧ z<(K:Int) ∧ Path K e 0 t v j z from
    go (W K) (U K) y (Nat.le_refl _) (Nat.le_refl _) low
  intro n
  induction n with
  | zero =>
    intro t v hi lo bound
    exact ⟨t,v,by omega,hi,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro t v hi lo bound
    by_cases inside : -(K:Int)≤2*v ∧ v<(K:Int)
    · exact ⟨t,v,by omega,hi,inside.1,inside.2,.refl _ _⟩
    cases t with
    | zero => omega
    | succ t =>
      have drop := contract (t:=t) big he (by omega) hi (by omega) inside
      obtain ⟨j,z,l,r,a,b,p⟩ :=
        ih t (step K e 0 (t+1) v) (by omega) (by omega) (by omega)
      exact ⟨j,z,l,r,a,b,.next p⟩

end Classification.Six.Signed
