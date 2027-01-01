import Classification.General.RadixInnerUniform
import Classification.General.RadixGroups

/-! Localize a realized line to one rotation group, with no enumeration of stable residues. The two global inner rates then follow from the same local peak and speed estimates. -/
namespace Classification.General.Radix
namespace Inner

open Projection LinePortion
variable {b m y n p j k α : Nat} {c v u z : Int} {f : Nat → Nat}

theorem stable_power (fac : b-1=2^α*m) (st : StableNonzero b u) (hy : u % ↑(b-1 : Nat) = ↑y) :
    2^α ∣ y := by
  obtain ⟨q,pos,ret⟩ := st.2
  have period (a : Nat) : (↑(2^(q*a) : Nat)*u) % ↑(b-1 : Nat) = u % ↑(b-1 : Nat) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ,Nat.pow_add,Int.ofNat_mul,Int.mul_assoc,Int.natCast_pow 2 q,
        Int.ofNat_two,Int.mul_emod _ ((2 : Int)^q*u),ret,← Int.mul_emod]
      exact ih
  have low := Nat.le_mul_of_pos_left α pos
  have multiple : 2^α ∣ 2^(q*α) :=
    Nat.pow_dvd_pow 2 low
  have hd := Int.ofNat_dvd.mpr (show 2^α∣b-1 by rw [fac];exact Nat.dvd_mul_right _ _)
  apply Int.ofNat_dvd.mp
  apply Int.dvd_of_emod_eq_zero
  rw [← hy,← period α,Int.emod_emod_of_dvd _ hd]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.ofNat_dvd.mpr multiple) (Int.dvd_mul_right _ _))

private def Along (b α n y : Nat) (c v : Int) : Prop :=
  2^α ∣ y ∧ ∃ (p j : Nat) (f : Nat → Nat) (u : Int),
    n ≤ p ∧ n ≤ j ∧ (j : Int)-p = v ∧ Witness b p j n c (StableNonzero b) f ∧
    u % ↑(b-1 : Nat) = ↑y ∧ PortionPhase b c (b^(p-n)) (b^p-b^(p-n)) f u

theorem localize (hb : 3≤b) (fac : b-1=2^α*m) (odd : m%2=1)
    (line : Realizes b c v (StableNonzero b)) :
    ∃ o : Orbit b, o.len≤m ∧ ∃ i<o.groups, Realizes b c v (o.Group i) := by
  have often (N : Nat) : ∃ n ≥ N, ∃ y, 1 ≤ y ∧ y < b-1 ∧ Along b α n y c v := by
    let n := N+1
    have high := Nat.pow_le_pow_right (by omega : 0 < b) (by unfold n; omega : 1 ≤ n)
    rw [Nat.pow_one] at high
    obtain ⟨p,j,f,hp,hj,slope,path⟩ := line n (by omega) n
    obtain ⟨u,st,phase⟩ := path.labels
    let y := (u % ↑(b-1 : Nat)).toNat
    have nz := st.1
    have lo := Int.emod_nonneg u (by omega : (↑(b-1 : Nat) : Int) ≠ 0)
    have hi := Int.emod_lt_of_pos u (by omega : (0 : Int) < ↑(b-1 : Nat))
    have val : u % ↑(b-1 : Nat) = ↑y := (Int.toNat_of_nonneg lo).symm
    exact ⟨n,by unfold n; omega,y,by omega,by omega,stable_power fac st val,
      p,j,f,u,hp,hj,slope,path,val,phase⟩
  obtain ⟨y,hy,hy',many⟩ := LinePrice.often_one (test := fun n y => Along b α n y c v) often
  obtain ⟨_,_,div,_⟩ := many 0
  obtain ⟨_,per,short⟩ := multiply_period odd fac div
  obtain ⟨o,len,k,_,key⟩ := of_period hb hy hy' per
  refine ⟨o,by omega,k%o.groups,Nat.mod_lt _ o.positive,?_⟩
  intro L hL N
  obtain ⟨n,hn,_,p,j,f,u,hp,hj,slope,path,val,phase⟩ := many (L+N)
  have agree : u%↑(b-1:Nat)=(↑(2^k*o.seed:Nat):Int)%↑(b-1:Nat) := by
    rw [val,← Int.ofNat_emod]
    exact congrArg (fun n : Nat => (n:Int)) key.symm
  exact ⟨p,j,f,by omega,by omega,slope,PreInner.change_precision (by omega) path phase agree
    (show o.Group (k%o.groups) _ from ⟨k,rfl,rfl⟩) (by omega) hL⟩

def LocalRates (o : Orbit b) :=
  ∀ i<o.groups,
   (∃ (d : Int) (K : Nat), (2:Int)-↑(PreInner.slow b)≤d ∧ Matched.LinearPeak b d K (o.Group i)) ∧
   ∀ a, Realizes b a 1 (o.Group i) → 2≤a

theorem rates (hb : 3≤b) (fac : b-1=2^α*m) (odd : m%2=1)
    (all : ∀ o : Orbit b, o.len≤m → LocalRates o) : PreInner.Rates b := by
  constructor
  · intro a v _ line
    obtain ⟨o,size,i,small,hit⟩ := localize hb fac odd line
    obtain ⟨_,_,lo,peak⟩ := (all o size i small).1
    exact Int.le_trans lo (hit.coefficient_lower (by omega) peak)
  intro a line
  obtain ⟨o,size,i,small,hit⟩ := localize hb fac odd line
  exact (all o size i small).2 a hit
end Inner

end Classification.General.Radix
