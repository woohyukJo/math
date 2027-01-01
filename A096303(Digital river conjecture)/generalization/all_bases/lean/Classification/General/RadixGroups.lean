import Classification.General.RadixGCD
import Classification.General.RadixLift
import Classification.General.InverseHit

/-! Decompose a stable cycle into its rotation groups. At any clock order with 2^h larger than the period, the jumps by b^h have exactly these orbits and the quotient period is coprime to b. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R : Nat}

namespace Orbit
variable (c : Orbit b)

def groups := Nat.gcd c.len (b^c.len)
def multiplicity := c.len/c.groups
def Group (i : Nat) (p : Int) := ∃ j, j%c.groups=i ∧ p=↑(2^j*c.seed:Nat)

theorem positive : 0<c.groups := Nat.gcd_pos_of_pos_left _ c.period.pos
theorem divides : c.groups∣c.len := Nat.gcd_dvd_left _ _
theorem split : c.multiplicity*c.groups=c.len := Nat.div_mul_cancel c.divides

theorem coprime : Nat.gcd c.multiplicity b=1 :=
  Radix.coprime c.period.pos (pow_grows (by decide : 2≤2) c.len)

theorem gcd (large : c.len<2^h) : Nat.gcd c.len (b^h)=c.groups := by
  have grow := pow_grows (by decide : 2≤2) c.len
  rcases Nat.le_total c.len h with le|le
  · exact settles c.period.pos grow le
  exact (settles c.period.pos large le).symm

theorem factor (large : c.len<2^h) : c.groups∣b^h := by
  rw [← c.gcd large];exact Nat.gcd_dvd_right _ _

theorem reach (large : c.len<2^h) (same : i%c.groups=j%c.groups) :
    ∃ t<c.multiplicity, c.atIndex (t*b^h+i)=c.atIndex j := by
  obtain ⟨t,_,eq⟩ := Radix.rotate (b:=b^h) c.period.pos (i:=i) (j:=j)
    (by rwa [c.gcd large])
  have pos : 0<c.multiplicity := by
    have split' := c.split
    have := c.period.pos
    by_cases none : c.multiplicity=0
    · rw [none,Nat.zero_mul] at split';omega
    exact Nat.pos_of_ne_zero none
  obtain ⟨m,key⟩ := c.factor large
  have cycle : c.len∣c.multiplicity*b^h := by
    rw [key,← Nat.mul_assoc,c.split];exact Nat.dvd_mul_right _ _
  refine ⟨t%c.multiplicity,Nat.mod_lt _ pos,c.index_eq.mpr ?_⟩
  have add := Nat.mod_add_div t c.multiplicity
  rw [← eq]
  have div : c.len∣(c.multiplicity*(t/c.multiplicity))*b^h := by
    rw [Nat.mul_right_comm]
    exact Nat.dvd_mul_right_of_dvd cycle _
  have total := congrArg (fun v => v*b^h) add
  dsimp only at total
  rw [Nat.add_mul] at total
  rw [← total,Nat.add_right_comm,← Nat.add_mod_mod _ (c.multiplicity*(t/c.multiplicity)*b^h),Nat.mod_eq_zero_of_dvd div,Nat.add_zero]

theorem stable : Projection.StableNonzero b ↑c.seed := by
  refine ⟨?_,c.len,c.period.pos,?_⟩
  · rw [← Int.ofNat_emod,Nat.mod_eq_of_lt c.small]
    have := c.pos;omega
  have eq := congrArg (fun x : Nat => (x:Int)) c.period.hit
  dsimp only at eq
  rwa [Int.ofNat_emod,Int.ofNat_emod,Int.ofNat_mul,Int.natCast_pow,Int.ofNat_two] at eq

theorem stable_group {p : Int} (hp : c.Group i p) :
    Projection.StableNonzero b p := by
  obtain ⟨j,_,rfl⟩ := hp
  rw [Int.ofNat_mul,Int.natCast_pow,Int.ofNat_two]
  exact c.stable.advance j

theorem rotate_group (large : c.len<2^h) (i : Nat) : Matched.Rotates (b^h) (c.Group i) := by
  rintro T div p ⟨j,group,rfl⟩
  refine ⟨T+j,?_,?_⟩
  · rw [← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (c.factor large) div),
      Nat.zero_add,group]
  rw [Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^T),Int.natCast_pow,Int.ofNat_two]

theorem index_mod (h : c.atIndex (i+t)=c.atIndex (j+t)) : i%c.groups=j%c.groups := by
  rw [Nat.add_comm i,Nat.add_comm j] at h
  have eq := cancel c.period (t:=t) (i:=i) (j:=j) h
  rw [← Nat.mod_mod_of_dvd i c.divides,eq,Nat.mod_mod_of_dvd _ c.divides]
end Orbit

end Classification.General.Radix
