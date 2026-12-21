import Classification.Six.Signed.Terminal

namespace Classification.Six.Signed
open Rows

/-- Only the stopping value of the signed descent is needed.
    The two forward paths need not take the same number of steps. -/
theorem join (law : Closing) : Fast.Join := by
  intro L
  obtain ⟨B,scales⟩ := Sort.scales
  obtain ⟨l,level,eq⟩ := law (L+B)
  let h := 6^l+11
  have : l<6^l := R.grows _
  obtain ⟨f,s⟩ := scales h (by unfold h;omega)
  obtain ⟨w,z,a,b,p,q⟩ := pair s
  obtain ⟨state,u,_⟩ := last s a.1 a.2 (Nat.sub_le (6^h) 1)
  obtain ⟨_,v,_⟩ := last s b.1 b.2 (Nat.sub_le (6^h) 1)
  have same := agree s eq a b
  unfold Walk at v
  rw [← same] at v
  exact ⟨l,by omega,_,inside s state,R.reachTrans p u,R.reachTrans q v⟩

theorem criterion (law : Closing) {e x y : Nat} (hx : Permitted e x)
    (hy : Permitted e y) : Meet 6 e x y ↔ (5 ∣ x+e ↔ 5 ∣ y+e) :=
  Fast.criterion (join law) hx hy

end Classification.Six.Signed
