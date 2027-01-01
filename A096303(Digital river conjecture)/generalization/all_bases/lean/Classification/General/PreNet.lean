import Classification.General.PreNetImage
import Classification.General.PreLaw

/-! The image criterion at a fixed clock. The successful inputs need bounded gaps only before the last digit additions. -/
namespace Classification.General.PreNearby
open PreUnitLift Spread

variable {b n m s x y N C : Nat} {a p : Int}

def Target (b : Nat) (a p : Int) (m s C : Nat) (z : Int) :=
  ∃ v : Nat, z=v ∧ Chart.Normal b (a+m) ⟨s,v⟩ p ∧ AtClock b a p m s C v

theorem normal_mod (l : Chart.Normal b a ⟨s,x⟩ p)
    (r : Chart.Normal b a ⟨s,y⟩ p) : x%(b-1)=y%(b-1) := by
  unfold Chart.Normal Chart.phase at l r
  have e := l.trans r.symm
  dsimp only at e
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show (x:Int)-s+a-1-((y:Int)-s+a-1)=x-y by omega,
    ← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod] at e
  exact Int.ofNat_inj.mp e

theorem of_seeds (hb : 2≤b) {P : Model b n}
    (seeds : P.Seeds (Target b a p m s C) N) : Net b a p m s C := by
  intro k hk
  obtain ⟨L,M,h⟩ := P.image hb hk seeds
  refine ⟨L,M,?_⟩
  intro A T j top long
  obtain ⟨xs,len,all⟩ := h A T j top long
  refine ⟨xs,len,?_⟩
  intro v l r fail
  apply all v l r
  rintro ⟨z,⟨w,rfl,norm,pass⟩,close⟩
  exact fail (fun vnorm => ⟨w,⟨by omega,by omega,normal_mod vnorm norm⟩,pass⟩)

end Classification.General.PreNearby
