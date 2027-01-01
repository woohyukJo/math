import Classification.General.RadixHalf
import Classification.General.PreMeshRotation

/-! At the chosen mesh order, every target phase is obtained by retaining at most half of the children. The group size bound uses no enumeration. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {t' u' : Nat}
open PreTag PreTerminal LinePortion
variable {P : Mark → Prop}

theorem Orbit.meshLarge (c : Orbit b) : c.len<2^(meshExtra b+23) := by
  have := mesh_big b
  have := c.width
  omega

theorem Orbit.meshRotate (c : Orbit b) (i : Nat) :
    Rotates (b^(meshExtra b+23)) (c.Group i) :=
  c.rotate_group c.meshLarge i

theorem Orbit.last_cells {z : Int} (source : c.Group i z) (target : c.Group i p) :
    ∃ l, 1≤l ∧ 2*l+2≤b ∧
      ((2:Int)^((b-l)*b^(meshExtra b+23))*z)%↑(b-1)=p%↑(b-1) := by
  obtain ⟨w,start,rfl⟩ := source
  obtain ⟨a,stop,rfl⟩ := target
  obtain ⟨n,lt,found⟩ := c.reach c.meshLarge (start.trans stop.symm)
  let R := b^(meshExtra b+23)
  have dv : c.len∣c.multiplicity*R := by
    obtain ⟨k,hk⟩ := c.factor c.meshLarge
    exact ⟨k,by unfold R;rw [hk,← Nat.mul_assoc,c.split]⟩
  have reduce (j : Nat) : c.atIndex (j*R+w)=c.atIndex (j%c.multiplicity*R+w) := by
    have e := congrArg (fun t => t*R) (Nat.mod_add_div j c.multiplicity).symm
    dsimp only at e
    rw [Nat.add_mul,Nat.mul_right_comm c.multiplicity] at e
    apply c.index_eq.mpr
    rw [e,Nat.add_right_comm,← Nat.add_mod_mod, Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_right_of_dvd dv _),Nat.add_zero]
  obtain ⟨t,_,high,small,eq⟩ := PreMesh.lap (by omega : 0<c.multiplicity) c.half n
  have val : c.atIndex (t*R+w)=c.atIndex a := by
    change c.atIndex (n*R+w)=c.atIndex a at found
    rw [reduce,← found,reduce n,eq]
  refine ⟨b-t,by omega,small,?_⟩
  rw [Nat.sub_sub_self (Nat.le_of_lt high),← Int.ofNat_two,← Int.natCast_pow,← Int.ofNat_mul,
    ← Nat.mul_assoc,← Nat.pow_add,← Int.ofNat_emod,← Int.ofNat_emod]
  exact congrArg (fun v : Nat => (v:Int)) val

end Classification.General.Radix
