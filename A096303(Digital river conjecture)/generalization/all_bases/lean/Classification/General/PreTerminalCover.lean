import Init

/-! A finite-cover version of the record-stabilization argument.
No equality test or enumeration of the record sets is needed. A
deterministic predecessor relation is enough to produce successors
at the same order after finitely many exceptions. -/
namespace Classification.General.PreTerminal

variable {α : Type} {P : Nat → α → Prop} {M : Nat → α → Prop}
    {R : Nat → α → α → Prop} {N : Nat}

private theorem minimum {P : Nat → Prop} {k : Nat} (some : P k) :
    ∃ n, P n ∧ ∀ j, P j → n ≤ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases shorter : ∃ j < k, P j
    · obtain ⟨j,l,u⟩ := shorter
      exact ih j l u
    exact ⟨k,some,fun j hj => Nat.le_of_not_gt (fun lt => shorter ⟨j,lt,hj⟩)⟩

def Cover (P : Nat → α → Prop) (k : Nat) (xs : List α) := ∀ x, P k x → x ∈ xs

/-- If every record at the next order has a usable predecessor and
each such next record is inherited whenever it is usable, the minimum
cover forces every present record to have a successor. -/
theorem successors (finite : ∃ xs, Cover P N xs)
    (unique : ∀ k ≥ N, ∀ x y z, R k x y → R k x z → y=z)
    (step : ∀ k ≥ N, ∀ y, P (k+1) y → ∃ x, P k x ∧ M k x ∧ R k x y)
    (inheritance : ∀ k ≥ N, ∀ y, P (k+1) y → M (k+1) y → P k y) :
    ∃ H ≥ N, ∀ k ≥ H, ∀ x, P k x → ∃ y, P k y ∧ R k x y := by
  classical
  let length := fun n => ∃ k ≥ N, ∃ xs : List α, xs.length = n ∧ Cover P k xs
  obtain ⟨init,first⟩ := finite
  obtain ⟨m,⟨H,large,basis,base,cover⟩,least⟩ :=
    minimum (show length init.length from ⟨N,Nat.le_refl _,init,rfl,first⟩)
  let live (k : Nat) (x : α) := M k x ∧ ∃ y, P (k+1) y ∧ R k x y
  have move (k : Nat) (hk : N ≤ k) (xs : List α) (size : xs.length = m)
      (all : Cover P k xs) :
      (∀ x, P k x → live k x) ∧ ∃ ys : List α, ys.length = m ∧ Cover P (k+1) ys := by
    let next (x) := if h : live k x then Classical.choose h.2 else x
    let keep x := decide (live k x)
    let ys := (xs.filter keep).map next
    have nextCover : Cover P (k+1) ys := by
      intro y existsY
      obtain ⟨x,px,mx,edge⟩ := step k hk y existsY
      have good : live k x := ⟨mx,y,existsY,edge⟩
      have out : next x = y := by
        rw [show next x = Classical.choose good.2 by unfold next; rw [dif_pos good]]
        exact unique k hk _ _ _ (Classical.choose_spec good.2).2 edge
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨all x px,decide_eq_true good⟩,out⟩
    have more := least ys.length ⟨k+1,by omega,ys,rfl,nextCover⟩
    have sub : (xs.filter keep).Sublist xs := List.filter_sublist
    have equal : (xs.filter keep).length = xs.length := by
      have := sub.length_le
      simp only [ys,List.length_map] at more
      omega
    have whole := List.filter_eq_self.mp (sub.eq_of_length equal)
    exact ⟨fun x hx => of_decide_eq_true (whole x (all x hx)),ys,
      by simp only [ys,List.length_map,equal,size],nextCover⟩
  have stable (k : Nat) (hk : H ≤ k) : ∃ xs : List α, xs.length = m ∧ Cover P k xs := by
    obtain ⟨j,rfl⟩ := Nat.le.dest hk
    clear hk
    induction j with
    | zero => exact ⟨basis,base,cover⟩
    | succ j ih =>
      obtain ⟨xs,size,all⟩ := ih
      exact (move (H+j) (by omega) xs size all).2
  have active (k : Nat) (hk : H ≤ k) (x : α) (present : P k x) : live k x := by
    obtain ⟨xs,size,all⟩ := stable k hk
    exact (move k (by omega) xs size all).1 x present
  refine ⟨H,large,?_⟩
  intro k hk x present
  obtain ⟨_,y,py,edge⟩ := active k hk x present
  exact ⟨y,inheritance k (by omega) y py (active (k+1) (by omega) y py).1,edge⟩

end Classification.General.PreTerminal
