import Classification.General.Alignment
import Classification.General.Digits
import Classification.General.PreChainSize

/-! The nonzero stable phase cycles for any radix. Each cycle is based at its smallest representative and carries its least positive return. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R : Nat}

structure Orbit (b : Nat) where
  seed : Nat
  len : Nat
  base : 3≤b
  pos : 0<seed
  small : seed<b-1
  period : LeastKey (b-1) seed seed len
  minimal : ∀ j, seed≤2^j*seed%(b-1)

theorem cancel (period : LeastKey D x x l) {t i j : Nat}
    (he : 2^(t+i)*x % D = 2^(t+j)*x % D) : i % l = j % l := by
  have ordered (u v : Nat) (hu : u ≤ v)
      (hh : 2^(t+u)*x % D = 2^(t+v)*x % D) : u % l = v % l := by
    let z := l*(t+u)-(t+u)
    have ge := Nat.le_mul_of_pos_left (t+u) period.pos
    have left : z+(t+u) = 0+l*(t+u) := by unfold z; omega
    have right : z+(t+v) = v-u+l*(t+u) := by unfold z; omega
    have delayed := congrArg (fun x => 2^z*x % D) hh
    dsimp only at delayed
    rw [Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mul_assoc,
        ← Nat.pow_add, ← Nat.pow_add, left, right, return_add period.hit,
        return_add period.hit, Nat.pow_zero, Nat.one_mul] at delayed
    have zero := Nat.mod_eq_zero_of_dvd ((period.return_iff _).mp delayed.symm)
    calc
      u % l = (u+(v-u)%l) % l := by rw [zero, Nat.add_zero]
      _ = v % l := by rw [Nat.add_mod_mod, Nat.add_sub_of_le hu]
  rcases Nat.le_total i j with h | h
  · exact ordered i j h he
  exact (ordered j i h he.symm).symm

namespace Orbit
variable (c : Orbit b)

def atIndex (j : Nat) := 2^j*c.seed%(b-1)

theorem zero : c.atIndex 0=c.seed := by
  rw [atIndex,Nat.pow_zero,Nat.one_mul,Nat.mod_eq_of_lt c.small]

theorem cycle (j : Nat) : c.atIndex (j%c.len)=c.atIndex j := return_mod c.period.hit j

theorem bounds (j : Nat) : 1≤c.atIndex j ∧ c.atIndex j<b-1 :=
  ⟨Nat.le_trans c.pos (c.minimal j),Nat.mod_lt _ (by have := c.base;omega)⟩

theorem index_eq : c.atIndex i=c.atIndex j ↔ i%c.len=j%c.len := by
  constructor
  · intro eq
    apply cancel c.period (t:=0)
    rwa [Nat.zero_add,Nat.zero_add]
  intro eq
  rw [← c.cycle i,eq,c.cycle]

theorem shift (i j : Nat) : c.atIndex (i+j)=2^i*c.atIndex j%(b-1) := by
  rw [atIndex,atIndex,Nat.pow_add,Nat.mul_assoc,Nat.mul_mod_mod]

theorem twice (j : Nat) : c.atIndex (j+1)=2*c.atIndex j%(b-1) := by
  rw [Nat.add_comm j 1,c.shift,Nat.pow_one]

theorem step (j : Nat) :
    (2*c.atIndex j<b-1 ∧ c.atIndex (j+1)=2*c.atIndex j) ∨
    (b-1<2*c.atIndex j ∧ c.atIndex (j+1)+(b-1)=2*c.atIndex j) := by
  have before := c.bounds j
  have next := c.bounds (j+1)
  rw [c.twice] at next ⊢
  by_cases low : 2*c.atIndex j<b-1
  · exact .inl ⟨low,Nat.mod_eq_of_lt low⟩
  rw [Nat.mod_eq_sub_mod (by omega : b-1≤2*c.atIndex j),
     Nat.mod_eq_of_lt (by omega : 2*c.atIndex j-(b-1)<b-1)] at next ⊢
  omega

theorem width : 2≤c.len ∧ c.len<b-1 := by
  have pos := c.period.pos
  have nontrivial : c.len≠1 := by
    intro one
    have same : c.atIndex 1=c.atIndex 0 := c.index_eq.mpr (by rw [one])
    have := c.step 0
    have := c.bounds 0
    have eq : c.atIndex (0+1)=c.atIndex 0 := same
    omega
  have cap : PreFast.Chain.Fits (fun j => j<c.len) (b-1-1) := by
    apply (PreFast.Chain.interval 1 (b-1)).map (R:=fun y i => c.atIndex i=y)
    · exact fun j _ => ⟨c.atIndex j,c.bounds _,rfl⟩
    intro _ _ i j l r eq same
    have := c.index_eq.mp (eq.trans same.symm)
    rwa [Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r] at this
  have lt := cap.bound
  rw [PreFast.Chain.full] at lt
  omega
end Orbit

end Classification.General.Radix
