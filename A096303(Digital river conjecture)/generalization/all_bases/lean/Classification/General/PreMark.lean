import Classification.General.PreTransfer

/-!
On each failing group the inverse test certifies the same lower
price. The adjacent-label condition now follows by reflexivity,
independently of the actual first speeds on the two groups.
-/
namespace Classification.General.Physical.Pre

open OrderedCharge.Batch Matched PreTail

variable {r : Obstruction.Row} {D : Requests.Data} {i e m : Nat}

/-- An ordinary clock-zero launch at the indicated price must reach
a simple target by its deadline. A negative value before reaching it
can be followed by arbitrary negative values, so it counts as failure. -/
def Fast (b a : Nat) (allow : Int → Prop) : Prop :=
  ∃ H M : Nat, ∀ h ≥ H, ∀ j, 1 ≤ j → j < b →
    ∀ (p : Int) (x : Nat → Int), allow p → Chart.Normal b a ⟨0,x 0⟩ p →
    (M : Int) ≤ x 0 →
    (∀ t, t < (j+1)*b^h → 0 ≤ x t → x (t+1) = Chart.positive b a t (x t).toNat) →
    ∃ t ≤ (j+1)*b^h, (↑(j*b^(h+1) : Nat) : Int) ≤ x t

def Pass (r : Obstruction.Row) (D : Requests.Data) (i : Nat) :=
  Fast r.b (fastAt r D i) (Group r i)

noncomputable def mark (r : Obstruction.Row) (D : Requests.Data) (i : Nat) : Option Nat := by
  classical
  exact if Pass r D i then none else some (fee r)

noncomputable def fixed (r : Obstruction.Row) (D : Requests.Data) :=
  choice r D (unitAt r D) (mark r D)

theorem unmarked {j : Nat} (hj : 3 ≤ j) :
    ¬ (fixed r D).bad j i ↔ Pass r D i := by
  classical
  change ¬ (j=2 ∨ (mark r D i).isSome = true) ↔ _
  by_cases h : Pass r D i <;> simp [mark,h,show j ≠ 2 by omega]

theorem is_marked {k : Nat} :
    mark r D i = some k ↔ ¬ Pass r D i ∧ fee r = k := by
  classical
  by_cases h : Pass r D i <;> simp [mark,h]

structure Obstructions (r : Obstruction.Row) (D : Requests.Data) : Prop where
  one : ∀ i < r.groups, ¬ Pass r D i → Candidate r D i (fastAt r D i)

def Listed (r : Obstruction.Row) (D : Requests.Data) :=
  ∀ i < r.groups, ∀ a, Candidate r D i a → fee r ∈ Obstruction.entries r.table.later i ∧ fee r ≤ a

theorem Obstructions.failures (O : Obstructions r D) (price : Speeds r D)
    (incl : Listed r D) : Failures r (mark r D) := by
  constructor
  · intro i hi k hk c line
    obtain ⟨failed,rfl⟩ := is_marked.mp hk
    have lo := (incl i hi _ (O.one i hi failed)).2
    exact Int.le_trans (Int.ofNat_le.mpr lo) ((fast_spec price hi).2.1 c line)
  · intro i hi k hk
    obtain ⟨failed,rfl⟩ := is_marked.mp hk
    exact (incl i hi _ (O.one i hi failed)).1
  intro i _ k l first second
  obtain ⟨_,rfl⟩ := is_marked.mp first
  obtain ⟨_,rfl⟩ := is_marked.mp second
  exact Nat.le_succ _

theorem Obstructions.remaining (O : Obstructions r D) (mem : (r,D) ∈ Requests.records)
    (peaks : PeakBatch.Peaks r D) (price : Speeds r D) (incl : Listed r D)
    (placed : PlacementTests (fixed r D) e m) : Remaining r D e m :=
  (price_free mem peaks).mpr ⟨mark r D,O.failures price incl,placed⟩

end Classification.General.Physical.Pre
