import Classification.General.GroupTiming
import Classification.General.LateTail
import Classification.General.DelayedWord

/-! The late-hold endpoint bound follows from the same subcritical peak
input as terminal projection. Use one cutoff for all sites of the row. -/
namespace Classification.General.GroupTiming

open SiteTiming FiniteEntrance Matched

variable {r : Obstruction.Row} {D : Requests.Data} {unit : Nat → Int}
  {h i j e d0 Y x k B stamp : Nat}

private theorem clocks {b U L h : Nat} (large : U*(b+1)^2+L*(b+1)+1 ≤ h) :
    U*(b*h+1)^2 ≤ h^3+1 ∧ L*(b*h+1) ≤ L*(b+1)*h := by
  have margin : b*h+1 ≤ (b+1)*h := by rw [Nat.succ_mul]; omega
  constructor
  · calc
      _ ≤ U*((b+1)*h)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left margin _)
      _ = U*(b+1)^2*h^2 := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ h*h^2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ h^3+1 := by rw [Nat.pow_succ' (n:=2)]; omega
  · calc
      _ ≤ L*((b+1)*h) := Nat.mul_le_mul_left _ margin
      _ = L*(b+1)*h := (Nat.mul_assoc _ _ _).symm

theorem Bounds.late_at (B : Bounds r D unit) (hr : r ∈ Obstruction.rows)
    (covered : Requests.Covered r D) (i : Nat) :
    ∃ N, ∀ h ≥ N, ∀ j < r.b, LateAt r D j i h (N*h) := by
  let g := Obstruction.nextGroup r.table i
  have hg : g < r.groups := Nat.mod_lt _ (Obstruction.row_groups hr).1
  have hb := (Obstruction.row_radix hr).1
  have upper : localFloor D g ≤ D.C :=
    Int.le_trans (B.range g hg).1 (Int.le_trans (B.range g hg).2 (cap_le covered hg))
  have up := covered.shape.2.2.2.2.2.2.1
  obtain ⟨_,peak⟩ := B.linear hr hg
  obtain ⟨U,L,delay⟩ := quadratic_delay (by omega : 2 ≤ r.b) peak
    (fun _ hp => rotates_group hr hp g) (by omega)
  refine ⟨U*(r.b+1)^2 + L*(r.b+1)+1+D.C.natAbs+r.b,?_⟩
  intro h hh j hj
  obtain ⟨start,finish⟩ := clocks
    (by omega : U*(r.b+1)^2 + L*(r.b+1)+1 ≤ h)
  have le : post r D j i ≤ localFloor D g := pre_le_floor (j:=j) covered hg
  have late : LateAt r D j i h (L*(r.b*h+1)) := lateAt_of_delayed (i:=i) (D:=D) (K:=L) (U:=fun F => U*(F+1)^2)
    hj (by omega) start (fun lo ord init seg ok ph => (delay le lo ord init seg ok ph).1)
  intro p lo f clock order init seg ok ph short
  exact Nat.le_trans (late clock order init seg ok ph short)
    (Nat.le_trans finish (Nat.mul_le_mul_right _ (by omega)))

/-- One cutoff for all post-hold groups, including at the first empty
column where no pre-hold delay is requested. -/
theorem Bounds.late (B : Bounds r D unit) (hr : r ∈ Obstruction.rows)
    (covered : Requests.Covered r D) :
    ∃ N, ∀ h ≥ N, ∀ i < r.groups, ∀ j ≤ r.J, LateAt r D j i h (N*h) := by
  let good (i : Fin r.groups) := B.late_at hr covered i.val
  obtain ⟨n,cap⟩ := fin_bound (fun i => Classical.choose (good i))
  refine ⟨n,?_⟩
  intro h hh i hi j hj
  have space := row_preceding hr
  intro p lo f clock order init seg ok ph short
  exact Nat.le_trans (Classical.choose_spec (good ⟨i,hi⟩) h (Nat.le_trans (cap _) hh) j (by omega)
    clock order init seg ok ph short) (Nat.mul_le_mul_right h (cap ⟨i,hi⟩))

end Classification.General.GroupTiming
