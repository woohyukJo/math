import Classification.General.PreTagOrbit
import Classification.General.PreZeroPhase
import Classification.General.MatchedCells

/-! The group arithmetic required by the two stabilized lists. The clock threshold can depend on the period. The earlier certificates retain threshold eight. -/
namespace Classification.General.PreTag
open Matched

variable {r : Obstruction.Row} {R₀ h i j k : Nat}

structure Tower (r : Obstruction.Row) (R₀ : Nat) : Prop extends PreTail.CycleData r where
  large : 11≤r.b
  stable : Projection.StableNonzero r.b ↑r.x
  cancel : ∀ {t i j : Nat}, 2^(t+i)*r.x%(r.b-1)=2^(t+j)*r.x%(r.b-1) → i%r.ell=j%r.ell
  gcd : ∀ k, R₀≤k → Nat.gcd r.ell (r.b^k)=r.groups

theorem checked (hr : r ∈ Obstruction.rows) : Tower r 8 :=
  ⟨PreTail.cycleData_of_row hr,(Obstruction.row_radix hr).1,Obstruction.row_stable_nonzero hr,
    fun {_ _ _} h => Obstruction.row_index_eq hr h,fun _ hk => gcd_eq hr hk⟩

namespace Tower
variable (a : Tower r R₀)
include a

theorem later (le : R₀≤h) : Tower r h :=
  ⟨a.toCycleData,a.large,a.stable,a.cancel,fun k l => a.gcd k (Nat.le_trans le l)⟩

theorem divides (le : R₀≤k) : r.groups∣r.b^k := by
  rw [← a.gcd k le];exact Nat.gcd_dvd_right _ _

theorem rotates (le : R₀≤k) (i : Nat) : Rotates (r.b^k) (Group r i) := by
  rintro T hT _ ⟨j,hj,rfl⟩
  have div := Nat.dvd_trans (a.divides le) hT
  refine ⟨T+j,?_,?_⟩
  · rwa [← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd div,Nat.zero_add]
  rw [Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^T),Int.natCast_pow,Int.ofNat_two]

theorem nonzero {p : Int} (ok : Group r i p) : Projection.StableNonzero r.b p := by
  obtain ⟨m,_,rfl⟩ := ok
  rw [Int.ofNat_mul,Int.natCast_pow,Int.ofNat_two]
  exact a.stable.advance m

theorem jump (hk : R₀≤k) (same : i%r.groups=j%r.groups) :
    ∃ n, (n*r.b^k+i)%r.ell=j%r.ell := by
  obtain ⟨n,_,hit⟩ := Radix.rotate (b:=r.b^k) (i:=i) (j:=j)
    a.period.pos (by rwa [a.gcd k hk])
  exact ⟨n,hit⟩
end Tower

end Classification.General.PreTag
