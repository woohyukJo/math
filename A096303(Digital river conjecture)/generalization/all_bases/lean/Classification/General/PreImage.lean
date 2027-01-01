import Classification.General.PreAffine

/-! The finite set in the last-reset argument comes before the choice
of the outer height. All price drops are covered by the same list of
shifts, whose length is at most b times the size of that set. -/
namespace Classification.General.Physical.Pre

open GroupTiming SiteTiming Matched Launch

variable {r : Obstruction.Row} {D : Requests.Data} {b H N : Nat} {C : Int} {xs : List Nat}

def LineEnd (r : Obstruction.Row) (D : Requests.Data) (H h : Nat) (xs : List Nat) :=
  ∀ i < r.groups, Pass r D i → ∀ j q T, 3 ≤ j → j ≤ r.J → j ≤ q → q < r.b →
    Inside r D h j q T → unitAt r D (Obstruction.nextGroup r.table i) < D.C+j-q →
    ∀ X, Free r.b h (D.C+j) (Group r (Obstruction.nextGroup r.table i))
      X T (r.b^h) → 0 ≤ X T → X T ≤ (resetHeight r D j h : Int) →
      ∃ w ∈ xs, Scale.L r.b H h+r.b ≤ w ∧
        X (cut r.b h q-1)+↑(pivotHeight r.b H : Nat)=w

def FiniteEnd (r : Obstruction.Row) (D : Requests.Data) : Prop :=
  ∃ N L : Nat, ∀ l H, L ≤ l → L ≤ H → Scale.Good r.b l H →
    ∃ xs : List Nat, xs.length ≤ N ∧ (∀ w ∈ xs, w < pivotHeight r.b H) ∧
      ∀ h, Scale.Strip r.b H h → LineEnd r D H h xs

def allOffsets (b H : Nat) (C : Int) (xs : List Nat) :=
  xs.flatMap fun w => (List.range b).map (offset b H C w)

theorem offset_count (b H : Nat) (C : Int) (xs : List Nat) :
    (allOffsets b H C xs).length=xs.length*b := by
  induction xs with
  | nil => simp [allOffsets]
  | cons w ws ih =>
    rw [allOffsets,List.flatMap_cons,List.length_append,List.length_map,List.length_range]
    rw [allOffsets] at ih
    rw [ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem offset_bound (hb : 128 ≤ b) (hh : 1 ≤ H) (cap : C.natAbs ≤ b)
    (small : ∀ w ∈ xs, w < pivotHeight b H) :
    ∀ δ ∈ allOffsets b H C xs, δ.natAbs ≤ b^(H+2) := by
  intro δ mem
  obtain ⟨w,here,has⟩ := List.mem_flatMap.mp mem
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp has
  exact size_offset hb hh cap (small w here) (List.mem_range.mp hu)

theorem FiniteEnd.offsets (set : FiniteEnd r D) (mem : (r,D) ∈ Requests.records)
    (hb : 128 ≤ r.b) : BoundedOffsets r D := by
  have hr := (List.of_mem_zip mem).1
  have cov := Requests.record_covered mem
  obtain ⟨N,L,image⟩ := set
  refine ⟨N*r.b,2,L+1,?_⟩
  intro l H hl hH scale
  obtain ⟨xs,count,small,paths⟩ := image l H (by omega) (by omega) scale
  have cap : D.C.natAbs ≤ r.b := by
    have := prices mem hb
    omega
  refine ⟨allOffsets r.b H D.C xs,?_,offset_bound hb (by omega) cap small,?_⟩
  · rw [offset_count]; exact Nat.mul_le_mul_right _ count
  intro h strip i hi pass j q T hj top start fit inside act X run low height
  obtain ⟨w,here,first,value⟩ := paths h strip i hi pass j q T hj top start fit inside act
    X run low height
  have hg : Obstruction.nextGroup r.table i < r.groups := Nat.mod_lt _ (Obstruction.row_groups hr).1
  have floor := min_le_floor cov hg
  have a := (unit_spec cov hg).1
  have width : (r.J:Int)+D.C-D.floorMin+2 ≤ r.b := cov.shape.2.2.2.2.2.2.2.2.2
  have large := strip.after
  have early : T < cut r.b h q := by unfold cut; have := inside.2;omega
  have eq := affine hb (by omega) early start (by omega) run (small w here) value
  refine ⟨_,List.mem_flatMap.mpr ⟨w,here,List.mem_map.mpr
    ⟨q-j,List.mem_range.mpr (by omega),rfl⟩⟩,?_,eq⟩
  rw [eq]
  exact positive hb cov strip first (by omega) start

end Classification.General.Physical.Pre
