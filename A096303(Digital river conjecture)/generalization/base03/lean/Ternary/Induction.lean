import Ternary.Two
import Ternary.Base
namespace Ternary

theorem runTrack {k K e M d : Nat} (hk : 1094 ≤ k) (hM : M=2*3^k)
    (hK : M-1 ≤ K) (hu : K ≤ M) (he : e ≤ 1)
    (hd : d = 3*3^k ∨ d = 5*3^k)
    (sp : Rev (2*k+2) (3*k)) (z : Int) (hy : ready k z) :
    ∃ v, Track k M v ∧ v 0 = (M:Int)-1-z ∧
      v M = (M:Int)-1-run K e (d-M) M z := by
  let y := fun n => run K e (d-n) n z
  refine ⟨_,trackBounds hk hM hK hu he hd sp y hy ?_,rfl,rfl⟩
  intro i hi
  unfold y
  rw [show d-(i+1) = d-1-i by omega]
  have t := splitRun K e (d-1-i) 1 i z
  rw [Nat.add_comm 1 i,show d-1-i+1=d-i by omega] at t
  rw [t,run,run,Nat.add_zero]

theorem both {k K e : Nat} (hk : 1094 ≤ k) (hK : 2*3^k-1 ≤ K)
    (hu : K ≤ 2*3^k) (he : e ≤ 1) (sp : Rev (2*k+2) (3*k)) : Remaining K e k := by
  constructor
  · refine ⟨by omega,?_⟩
    intro z hz
    obtain ⟨v,hv,_,eq⟩ := runTrack hk rfl hK hu he (Or.inr rfl) sp z hz
    have a := firstExit hk rfl hv
    have b := hv.lower (2*3^k) (by omega)
    rw [show 5*3^k-2*3^k=3*3^k by omega] at eq
    rw [show 5*3^k-3*3^k=2*3^k by omega]
    unfold middle center
    dsimp only
    omega
  · refine ⟨by omega,?_⟩
    intro z hz
    unfold middle center at hz
    dsimp only at hz
    obtain ⟨v,hv,start,eq⟩ := runTrack hk rfl hK hu he (Or.inl rfl) sp z
      (by unfold ready center; omega)
    have a := secondExit hk rfl hv (by omega)
    have b := hv.lower (2*3^k) (by omega)
    rw [show 3*3^k-2*3^k=3^k by omega] at eq
    rw [show 3*3^k-3^k=2*3^k by omega]
    unfold near center
    omega

theorem preparation : Preparation := by
  apply prepare
  apply intervals
  intro r
  have h := scaleLower r
  have e : scale (r+1)=3^(scale r) := rfl
  exact ⟨both (by omega) (by omega) (by omega) (by decide) (special r),
    both (by omega) (by omega) (by omega) (by decide) (special r)⟩

theorem signed (r : Nat) :
    Collapse (2*scale r-1) 0 ∧ Collapse (2*scale (r+1)) 1 :=
  signedInduction base preparation r

end Ternary
