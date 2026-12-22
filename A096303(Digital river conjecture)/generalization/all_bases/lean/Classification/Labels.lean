import Classification.Cycles

namespace Classification

/-- A label on residues with a bounded witness for each pair of equal labels. -/
structure CycleTable (m : Nat) (label : Nat → Nat) (period : Nat) : Prop where
  stable : ∀ u : Fin m, label ((2*u.val)%m)=label u.val
  covers : ∀ u v : Fin m, label u.val=label v.val →
    ¬ ∀ i : Fin period, (2^i.val*u.val)%m≠v.val

variable {m p b d x y : Nat} {l : Nat → Nat}

theorem CycleTable.power (t : CycleTable m l p) (hm : 0<m) (x i : Nat) :
    l ((2^i*x)%m)=l (x%m) := by
  induction i with
  | zero => rw [Nat.pow_zero,Nat.one_mul]
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc,← Nat.mul_mod_mod]
    exact (t.stable ⟨_,Nat.mod_lt _ hm⟩).trans ih

theorem CycleTable.cycle (t : CycleTable m l p) (hm : 0<m) (x y : Nat) :
    SameCycle m x y ↔ l (x%m)=l (y%m) := by
  constructor
  · rintro ⟨i,j,e⟩
    rw [← t.power hm x i,e,t.power hm]
  intro eq
  apply Classical.byContradiction
  intro hcycle
  apply t.covers ⟨x%m,Nat.mod_lt _ hm⟩ ⟨y%m,Nat.mod_lt _ hm⟩ eq
  intro i h
  apply hcycle
  refine ⟨i.val,0,?_⟩
  rw [Nat.pow_zero,Nat.one_mul,← Nat.mul_mod_mod]
  exact h

theorem CycleTable.invariant (t : CycleTable m l p) (hb : 2≤b) (hm : 0<m)
    (dvd : m ∣ b-1) (d x i : Nat) :
    l ((term b d x i+d)%m)=l ((x+d)%m) := by
  rw [← Nat.mod_mod_of_dvd _ dvd,shifted hb,Nat.mod_mod_of_dvd _ dvd,t.power hm]

def unitLabel (r : Nat) := if r=0 then 0 else 1
def octLabel (r : Nat) :=
  if r=0 then 0 else if r=1 ∨ r=2 ∨ r=4 then 1 else 3
def decLabel (r : Nat) := Nat.gcd 9 r

theorem table6 : CycleTable 5 unitLabel 4 := by constructor <;> decide
theorem table7 : CycleTable 3 unitLabel 2 := by constructor <;> decide
theorem table8 : CycleTable 7 octLabel 3 := by constructor <;> decide
theorem table10 : CycleTable 9 decLabel 6 := by constructor <;> decide

theorem decimalLabel (v : Nat) : decLabel (v%9) = Nat.gcd v 9 := by
  unfold decLabel
  rw [Nat.gcd_comm v 9,Nat.gcd_rec 9 v,Nat.gcd_comm]

/-- Every residue occurs at a positive start even if the drift is large. -/
theorem labelWitness (d r : Nat) (hr : r<m) : ∃ x, 0<x ∧ (x+d)%m=r := by
  have := Nat.le_mul_of_pos_left (d+1) (by omega : 0<m)
  refine ⟨m*(d+1)+r-d,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega),Nat.mul_add_mod,Nat.mod_eq_of_lt hr]

theorem Meet.label (h : Meet b d x y) (hb : 2≤b) (hm : 0<m) (dvd : m ∣ b-1)
    (t : CycleTable m l p) : l ((x+d)%m)=l ((y+d)%m) :=
  (t.cycle hm _ _).mp (h.cycle hb dvd)

theorem octalNecessary (h : Meet 8 d x y) :
    octLabel ((x+d)%7)=octLabel ((y+d)%7) :=
  h.label (by decide) (by decide) (by decide) table8

theorem decimalNecessary (h : Meet 10 d x y) :
    Nat.gcd (x+d) 9=Nat.gcd (y+d) 9 := by
  rw [← decimalLabel,← decimalLabel]
  exact h.label (by decide) (by decide) (by decide) table10

end Classification
