import Classification.General.RadixGroups
import Classification.General.SelectedEntrance

/-! A table-independent reduction to the two common placement principles. It applies at every nonzero stable cycle and all nonnegative drifts. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R : Nat}

variable {c : Orbit b} {C A : Int} {T W K L U : Nat}

structure Pair (c : Orbit b) (e x y : Nat) : Prop where
  left : Permitted e x
  right : Permitted e y
  equal : (x+e)%(b-1)=(y+e)%(b-1)
  phase : ∃ k<c.len, c.atIndex k+(x+e)%(b-1)=b-1

theorem Pair.nonzero (pair : Pair c e x y) (eq : b-1=2^α*m) :
    (x+e)%m≠0 ∧ (y+e)%m≠0 := by
  obtain ⟨j,_,h⟩ := pair.phase
  have hd : m∣b-1 := eq ▸ Nat.dvd_mul_left _ _
  have same : (x+e)%m=(y+e)%m := by
    rw [← Nat.mod_mod_of_dvd _ hd,pair.equal,Nat.mod_mod_of_dvd _ hd]
  suffices first : (x+e)%m≠0 from ⟨first,same ▸ first⟩
  intro bad
  have mul : m∣c.atIndex j := by
    have dv : m∣(x+e)%(b-1) := (Nat.dvd_mod_iff hd).mpr (Nat.dvd_of_mod_eq_zero bad)
    rw [show c.atIndex j=b-1-(x+e)%(b-1) by omega]
    exact Nat.dvd_sub hd dv
  have high : b-1∣2^(c.len*α)*c.atIndex j := by
    rw [eq]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left _ c.period.pos)) mul
  have zero := Nat.mod_eq_zero_of_dvd high
  rw [← c.shift,c.index_eq.mpr (by rw [Nat.add_comm,Nat.add_mul_mod_self_left] :
      (c.len*α+j)%c.len=j%c.len)] at zero
  have := c.bounds j;omega

theorem Pair.same (pair : Pair c e x y) (eq : b-1=2^α*m) :
    SameCycle m (x+e) (y+e) := by
  have dvd : m∣b-1 := eq ▸ Nat.dvd_mul_left _ _
  apply SameCycle.of_mod
  rw [← Nat.mod_mod_of_dvd _ dvd,pair.equal,Nat.mod_mod_of_dvd _ dvd]

def Works (c : Orbit b) (e : Nat) :=
  ∀ x y, Pair c e x y → Meet b e x y

theorem classify (hb : 3≤b) (eq : b-1=2^α*m) (hm : m%2=1)
    (all : ∀ c : Orbit b, c.len≤m → Works c e) : ExactCycles b m e := by
  have base : 2≤b := by omega
  apply (equalResidue_iff base eq).mpr
  intro x y hx hy same _
  have matched : (term b e x α+e)%(b-1)=(term b e y α+e)%(b-1) := by
    rw [shifted base,shifted base,← Nat.mul_mod_mod,same,Nat.mul_mod_mod]
  have l := permittedTerm hx b α
  have r := permittedTerm hy b α
  apply Meet.lift (i:=α) (j:=α)
  by_cases zero : (term b e x α+e)%(b-1)=0
  · exact aligned b base e _ _ l r (Nat.dvd_of_mod_eq_zero zero)
      (Nat.dvd_of_mod_eq_zero (matched.symm.trans zero))
  obtain ⟨c,size,phase⟩ := cover hb eq hm zero
  exact all c size _ _ ⟨l,r,matched,phase⟩

def Entry (b e x y L U : Nat) (h Y : Nat) :=
  EarlyHit b e (b^h) Y L U x ∧ EarlyHit b e (b^h) Y L U y

theorem direct (eq : b-1=2^α*m) (hm : m%2=1) (pair : Pair c e x y)
    (hu : 0<u) (h0 : Nat)
    (pass : ∀ d, e<d → ∃ N, ∀ h Y, N<h → h%u=h0%u → b*b^(h+h)≤Y →
      BridgeBoundary b e d h Y C → Entry b e x y L U h Y) : Meet b e x y := by
  obtain ⟨d,large,place⟩ := early_rectangle c.base e (y+e) L U C eq hm hu h0
  obtain ⟨N,go⟩ := pass d large
  obtain ⟨h,Y,z,hn,key,room,edge,_,_,_,merge⟩ := place N
  obtain ⟨a,w⟩ := go h Y hn key room edge
  obtain ⟨i,l⟩ := merge x (pair.same eq) a
  obtain ⟨j,r⟩ := merge y (SameCycle.refl _ _) w
  exact ⟨i,j,l.trans r.symm⟩

theorem selected (eq : b-1=2^α*m) (hm : m%2=1) (pair : Pair c e x y)
    (large : 6*b≤K) (exit : LocalExitLaw b m T W K A)
    (control : ShiftControl b e K C (Entry b e x y L U)) : Meet b e x y := by
  obtain ⟨l,r⟩ := pair.nonzero eq
  exact ShiftControl.meet control c.base eq hm large exit (pair.same eq) l r

end Classification.General.Radix
