import ZeroCycle.Short.Seed0
import ZeroCycle.Short.Seed1
import ZeroCycle.Short.Seed2
import ZeroCycle.Short.Seed3
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem seed : R.Seed := by
  have := R.low
  have := R.maxD
  rcases (show D=5 ∨ D=6 ∨ D=7 ∨ D=8 ∨ D=9 ∨ D=10 ∨ D=11 ∨ D=12 ∨ D=13 ∨ D=14 ∨ D=15 by omega) with
    h|h|h|h|h|h|h|h|h|h|h
  · exact R.seed5 h
  · exact R.seed6 h
  · exact R.seed7 h
  · exact R.seed8 h
  · exact R.seed9 h
  · exact R.seed10 h
  · exact R.seed11 h
  · exact R.seed12 h
  · exact R.seed13 h
  · exact R.seed14 h
  · exact R.seed15 h

theorem seedRun : ∃ v, ∀ x : Int, -2*(R.B:Int)≤x ∧ x≤2*(R.M:Int)+2*D ∧ R.EqD x (-1) →
    R.run (R.param R.k₀) 0 0 R.B x=v := by
  obtain ⟨v,h⟩ := R.seed
  refine ⟨v,?_⟩
  rintro x ⟨lo,hi,ph⟩
  let z := (x+(2*R.B+2*D)).toNat
  have a : (z:Int)=x+(2*R.B+2*D) := by unfold z;omega
  have hz : R.EqD z R.B := by
    obtain ⟨n,q⟩ := R.Bphase
    obtain ⟨m,t⟩ := ph
    exact ⟨n+m+2,by rw [Int.mul_add,Int.mul_add];omega⟩
  have mod : z%D=R.B%D := by
    have t := (R.divPhase z).symm.trans (hz.trans (R.divPhase R.B))
    have := Nat.mod_lt z R.dPos
    have := Nat.mod_lt R.B R.dPos
    have := t.small (by omega) (by omega) (by omega) (by omega)
    omega
  have := R.Blarge
  have := R.squareLarge
  have e := h z (by omega) mod (by
    simp only [member,if_true,decide_eq_true_eq,R.B_eq,← R.base]
    unfold M at *;omega)
  rwa [show (z:Int)-(2*R.B+2*D)=x by omega] at e
end ZeroCycle.Short.Radix
