import Classification.Six.Sort.Reduction

namespace Classification.Six.Sort

/-- A common visit of the reduced residues at arbitrarily large
    local parameters suffices, with no prescribed visit times. -/
def LocalMeeting := ∀ L, ∃ m≥L, ∃ z<6^(length m), ∀ u≤6*(m+1),
  inA (u+inner m) → R.Reaches (inner m) u z

theorem nonzero (law : LocalMeeting) (e : Nat) : OneLabel 6 e 5 unitLabel 1 := by
  intro x y _ _ lx ly
  obtain ⟨L,g⟩ := reduction
  obtain ⟨m,b,z,small,meet⟩ := law (L+e+x+y+100)
  obtain ⟨N,d,reduce⟩ := g m (by omega) e (x+y) (by omega)
  have localPath (a : Nat) (le : a≤x+y) (one : unitLabel ((a+e)%5)=1) :
      ∃ i, term 6 e a i=N*6^(length m)+z := by
    have nz : (a+e)%5≠0 := by unfold unitLabel at one;split at one <;> omega
    obtain ⟨u,h,tag,p⟩ := reduce a le nz
    have join := meet u h tag
    rw [← d] at join
    have lifted : R.Reaches e (N*6^(length m)+u) (N*6^(length m)+z) :=
      R.prefixReach (L:=length m) join small
    obtain ⟨i,q⟩ := R.reachTrans p lifted
    exact ⟨i,(Gate.termIter R _ _ _).trans q⟩
  obtain ⟨i,a⟩ := localPath x (by omega) lx
  obtain ⟨j,b⟩ := localPath y (by omega) ly
  exact ⟨i,j,a.trans b.symm⟩

theorem cycles (law : LocalMeeting) (e : Nat) : ExactCycles 6 5 e :=
  sixFromNonzero (nonzero law e)

theorem criterion (law : LocalMeeting) {e x y : Nat} (hx : Permitted e x) (hy : Permitted e y) :
    Meet 6 e x y ↔ (5 ∣ x+e ↔ 5 ∣ y+e) := by
  rw [cycles law e x y hx hy,table6.cycle (by decide)]
  unfold unitLabel
  split <;> split <;> omega

end Classification.Six.Sort
