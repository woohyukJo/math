import Classification.General.RadixClock
import Classification.General.PreZeroLaunch

/-! General zero-lead test for a signed launch, with no table assumption. One coefficient throughout the group suffices. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

theorem Orbit.data (c : Orbit b) : PreTail.CycleData c.asRow :=
  ⟨Nat.le_trans (by decide : 2≤3) c.base,c.period⟩

theorem Orbit.phase (c : Orbit b) (i j : Nat) :
    PreTail.phase c.asRow i j=c.back i j := c.cycle _

theorem inverse_of_row (inv : PreTail.Inverse c.asRow f i n) : Inverse c i f n := by
  obtain ⟨V,mod,price,step⟩ := inv
  refine ⟨V,?_,price,step⟩
  intro j hj
  rw [← c.phase]
  exact mod j hj

/-- Signed launch below the target until the deadline. Only the phase
of the last input is prescribed. -/
abbrev Launch (c : Orbit b) (f i h l : Nat) (x : Nat → Int) :=
  PreTail.Launch c.asRow f i h l x

def Often (c : Orbit b) (f i : Nat) := ∀ N, ∃ h≥N, ∃ l x, Launch c f i h l x

theorem Often.inverse (hit : Often c f i) (pos : 1≤f) (n : Nat) : Inverse c i f n := by
  obtain ⟨N,room⟩ := PreTail.eventual_room (Nat.le_trans (by decide : 2≤3) c.base) f n
  obtain ⟨h,hn,_,_,l⟩ := hit N
  exact inverse_of_row (l.inverse c.data pos (room h hn))

def Failed (c : Orbit b) (g i : Nat) :=
  ∃ f, g≤f ∧ f≤g+1 ∧ ∀ j<c.len, j%c.groups=i → Often c f j

theorem Orbit.back_mod (c : Orbit b) (i j : Nat) :
    c.back (i%c.len) j=c.back i j := by
  have large := Nat.le_mul_of_pos_left (j+1) c.period.pos
  unfold Orbit.back
  apply c.index_eq.mpr
  rw [Nat.add_sub_assoc (by omega),Nat.add_sub_assoc (by omega),Nat.mod_add_mod]

theorem Failed.test (hit : Failed c (G i) i) (floor : 6≤G i) (cap : G i≤L+2) :
    Run.Test c L G i := by
  obtain ⟨f,left,right,all⟩ := hit
  refine ⟨floor,cap,?_⟩
  intro j eq
  obtain ⟨V,h,m,n⟩ := (all (j%c.len) (Nat.mod_lt _ c.period.pos)
    (by rwa [Nat.mod_mod_of_dvd _ c.divides])).inverse (by omega) (cutoff b)
  refine ⟨f,left,right,V,?_,m,n⟩
  intro k hk
  rw [← c.back_mod j k]
  exact h k hk

end Classification.General.Radix
