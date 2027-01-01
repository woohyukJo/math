import Classification.General.RadixPaired

/-! A rotation group has at most (b-2)/2 representatives. For even moduli all stable representatives are even. For odd moduli a full odd period is disjoint from its negative. -/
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

namespace Orbit
variable (c : Orbit b)

theorem even_parts (odd : b%2=1) (i : Nat) : 2*(c.atIndex i/2)=c.atIndex i := by
  have := c.period.pos
  have := c.step (i+c.len-1)
  rw [Nat.sub_add_cancel (by omega : 1≤i+c.len),c.add_len] at this
  omega

theorem half_odd (odd : b%2=1) : 2*c.len+2≤b := by
  have cap : PreFast.Chain.Fits (fun j => j<c.len) ((b-1)/2-1) := by
    apply (PreFast.Chain.interval 1 ((b-1)/2)).map (R:=fun y i => c.atIndex i/2=y)
    · intro i _
      have := c.even_parts odd i
      have := c.bounds i
      exact ⟨_,⟨by omega,by omega⟩,rfl⟩
    intro _ _ i j l r a f
    have := c.even_parts odd i
    have := c.even_parts odd j
    have eq := c.index_eq.mp (by omega : c.atIndex i=c.atIndex j)
    rwa [Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r] at eq
  have := cap.bound
  rw [PreFast.Chain.full] at this
  have := c.base;omega

theorem no_opposite (odd : c.len%2=1) (l : i<c.len) (r : j<c.len) :
    c.atIndex i+c.atIndex j≠b-1 := by
  have ordered (u v : Nat) (le : u≤v) (last : v<c.len)
      (sum : c.atIndex u+c.atIndex v=b-1) : False := by
    have paired (d : Nat) : c.atIndex (u+d)+c.atIndex (v+d)=b-1 := by
      induction d with
      | zero => exact sum
      | succ d ih =>
        change c.atIndex (u+d+1)+c.atIndex (v+d+1)=b-1
        rcases c.step (u+d) with a|a <;> rcases c.step (v+d) with e|e <;> omega
    have shifted := paired (v-u)
    rw [Nat.add_sub_of_le le] at shifted
    have same : c.atIndex u=c.atIndex (v+(v-u)) := by omega
    obtain ⟨k,dvd⟩ := c.returns (by omega) same
    have ne : u≠v := by
      rintro rfl
      have := c.step u;omega
    have nonzero : k≠0 := by intro z;rw [z,Nat.mul_zero] at dvd;omega
    have upper : k<2 := by
      apply Nat.lt_of_not_ge;intro big
      have := Nat.mul_le_mul_left c.len big;omega
    rw [show k=1 by omega,Nat.mul_one] at dvd;omega
  intro sum
  rcases Nat.le_total i j with le|le
  · exact ordered i j le r sum
  exact ordered j i le l (by omega)

theorem half_period (odd : c.len%2=1) : 2*c.len+2≤b := by
  let f := fun j => if j<c.len then c.atIndex j else b-1-c.atIndex (j-c.len)
  have inj (u v : Nat) (l : u<c.len) (r : v<c.len) (eq : c.atIndex u=c.atIndex v) : u=v := by
    have := c.index_eq.mp eq
    rwa [Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r] at this
  have cap : PreFast.Chain.Fits (fun j => j<2*c.len) (b-1-1) := by
    apply (PreFast.Chain.interval 1 (b-1)).map (R:=fun y i => f i=y)
    · intro i _
      have := c.bounds i
      have := c.bounds (i-c.len)
      exact ⟨f i,by unfold f;split <;> omega,rfl⟩
    intro _ _ i j l r a h
    have := c.bounds (i-c.len)
    have := c.bounds (j-c.len)
    unfold f at a h
    split at a <;> split at h
    · exact inj i j (by omega) (by omega) (by omega)
    · exact False.elim (c.no_opposite odd (i:=i) (j:=j-c.len) (by omega) (by omega) (by omega))
    · exact False.elim (c.no_opposite odd (i:=j) (j:=i-c.len) (by omega) (by omega) (by omega))
    have := inj (i-c.len) (j-c.len) (by omega) (by omega) (by omega);omega
  have := cap.bound
  rw [PreFast.Chain.full] at this
  have := c.base;omega

theorem half : 2*c.multiplicity+2≤b := by
  have := c.positive
  have eq := c.split
  by_cases one : c.groups=1
  · rw [one,Nat.mul_one] at eq
    rw [eq]
    rcases Nat.mod_two_eq_zero_or_one b with even|odd
    · have ne := c.coprime
      rw [eq] at ne
      apply c.half_period
      by_cases zero : c.len%2=0
      · have two := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero zero) (Nat.dvd_of_mod_eq_zero even)
        rw [ne] at two;omega
      omega
    exact c.half_odd odd
  have := Nat.mul_le_mul_left c.multiplicity (by omega : 2≤c.groups)
  have := c.width;omega
end Orbit

end Classification.General.Radix
