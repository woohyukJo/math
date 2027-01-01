import Classification.General.CenterInverse

/-! A pull of the inverse comparison retains every unsafe preimage.
Merging two intervals need only enlarge the union. We do not need
any sortedness assumption on the proposed data. -/
namespace Classification.General.Center

variable {b k p : Nat} {r shift adj y z i x : Int} {J : Job}
    {xs ys : List Box} {relax : Bool}

def holds (xs : List Box) (x : Int) := ∃ v ∈ xs, v.lo ≤ x ∧ x ≤ v.hi

theorem add_keeps {l h : Int} (inList : holds xs x) : holds (add b l h xs) x := by
  rw [add.eq_def]
  split
  · exact inList
  obtain ⟨v,mem,low,high⟩ := inList
  cases xs with
  | nil => exact (List.not_mem_nil mem).elim
  | cons w ws =>
    simp only
    split
    · rcases List.mem_cons.mp mem with eq|tail
      · subst v
        exact ⟨_,List.mem_cons_self,Int.le_trans (Int.min_le_right _ _) low,
          Int.le_trans high (Int.le_max_right _ _)⟩
      exact ⟨v,List.mem_cons_of_mem _ tail,low,high⟩
    exact ⟨v,List.mem_cons_of_mem _ mem,low,high⟩

theorem add_puts {l h : Int} (low : l ≤ x) (high : x ≤ h) :
    holds (add b l h xs) x := by
  rw [add.eq_def,if_neg (by omega : ¬ h < l)]
  cases xs with
  | nil => exact ⟨_,List.mem_cons_self,low,high⟩
  | cons w ws =>
    simp only
    split
    · exact ⟨_,List.mem_cons_self,Int.le_trans (Int.min_le_left _ _) low,
        Int.le_trans high (Int.le_max_left _ _)⟩
    exact ⟨_,List.mem_cons_self,low,high⟩

theorem inverse_keeps {v : Box} (inList : holds xs x) :
    holds (inverse b r shift adj relax v xs) x := by
  simp only [inverse]
  split
  · exact inList
  split
  · exact inList
  exact add_keeps inList

theorem inverse_puts (hb : 2 ≤ b) {v : Box}
    (low : 0 ≤ z) (top : z < Q b) (eq : z%↑(b-1 : Nat) = r)
    (bound : value b z+adj ≤ y) (exactly : relax = true ∨ y = value b z+adj)
    (l : v.lo ≤ y) (h : y ≤ v.hi) :
    holds (inverse b r shift adj relax v xs) (shift+z) := by
  have cap : value b z < (Q b:Int)+3*↑(b-1 : Nat) := by
    have := digits_power_bound (k:=3) hb (by change z.toNat < Q b; omega)
    unfold value; omega
  have positive : 0 ≤ value b z := by unfold value; omega
  have high := last_upper hb low top eq (by omega : value b z ≤ v.hi-adj)
  simp only [inverse]
  rw [if_neg (by omega : ¬ v.hi-adj < 0)]
  split
  · rename_i impossible
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at impossible
    rcases exactly with yes|same
    · simp [yes] at impossible
    omega
  apply add_puts _ (by omega)
  split
  · rw [← eq, ← Int.toNat_of_nonneg low, ← Int.ofNat_emod]
    have := Nat.mod_le z.toNat (b-1)
    omega
  have same : y = value b z+adj := exactly.resolve_left (by assumption)
  have := last_lower hb low top eq (by omega : v.lo-adj-1 < value b z)
  omega

theorem fold_keeps (inList : holds xs x) :
    holds (ys.foldr (inverse b r shift adj relax) xs) x := by
  induction ys with
  | nil => exact inList
  | cons _ _ ih => exact inverse_keeps ih

theorem fold_puts (hb : 2 ≤ b) (low : 0 ≤ z) (top : z < Q b) (eq : z%↑(b-1 : Nat) = r)
    (bound : value b z+adj ≤ y) (exactly : relax = true ∨ y = value b z+adj)
    (bad : holds ys y) : holds (ys.foldr (inverse b r shift adj relax) xs) (shift+z) := by
  obtain ⟨v,mem,l,h⟩ := bad
  induction ys with
  | nil => exact (List.not_mem_nil mem).elim
  | cons u us ih =>
    rcases List.mem_cons.mp mem with eq'|old
    · subst u
      exact inverse_puts hb low top eq bound exactly l h
    exact inverse_keeps (ih old)

theorem sentinel (small : -4*↑(Q J.b) ≤ x) (under : x < -↑(Q J.b)) :
    holds (pull J p k i ys) x := by
  apply fold_keeps
  apply fold_keeps
  exact ⟨_,List.mem_cons_self,small,by simp; omega⟩

end Classification.General.Center
