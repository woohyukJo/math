import Classification.General.PreHighDrop

/-! A short carry is repaired on the first clock past T. A longer
carry may take one more step, but then the surplus pays for a full
additional row. -/
namespace Classification.General.PreHigh

variable {b k T i a j : Nat} {x : Nat → Int}

private theorem earliest {v : Nat → Int} (start : i < j) (hit : v j < 0) :
    ∃ s, i < s ∧ s ≤ j ∧ v s < 0 ∧ ∀ t, i < t → t < s → 0 ≤ v t := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases some : ∃ t, i < t ∧ t < j ∧ v t < 0
    · obtain ⟨t,l,u,low⟩ := some
      obtain ⟨s,ls,us,here,pre⟩ := ih _ u l low
      exact ⟨s,ls,by omega,here,pre⟩
    exact ⟨j,start,Nat.le_refl _,hit,
      fun t l u => Int.le_of_not_gt (fun neg => some ⟨t,l,u,neg⟩)⟩

namespace Drop

variable (d : Drop b k T i a x)
include d

theorem repair (live : ∀ j, i < j → j ≤ T → 0 ≤ deficit b T x j) :
    deficit b T x (T+1) < 0 ∨
      (0 ≤ x (T+1) ∧ deficit b T x (T+2) < -(b:Int)) := by
  have base := d.watch.base
  have pos := live _ d.early (Nat.le_refl _)
  have earlier := fun t l u => live t l (Nat.le_of_lt u)
  have cap0 := d.control d.early (Nat.le_refl _) earlier
  have first := d.post (j:=0) (by decide) pos cap0
  simp only [Nat.add_zero,digits_zero] at first
  have cost := d.cost
  by_cases small : k ≤ b/4
  · have high := d.short_bound small d.early (Nat.le_refl _) earlier
    have digit := short_charge base small cost
      (by omega : (deficit b T x T).toNat < (b-1)*k)
    exact .inl (by omega)
  by_cases done : deficit b T x (T+1) < 0
  · exact .inl done
  have high : b/4 < k := by omega
  have large := (large_order base high).2
  have charge := long_charge base high cap0
  have cap1 : (deficit b T x (T+1)).toNat ≤ cap b k := by
    unfold cap at cap0 ⊢
    omega
  have second := d.post (Nat.le_refl 1) (by omega) cap1
  rw [digits_small (by omega : 2 ≤ b) 1 (by omega),
    show T+1+1=T+2 by omega] at second
  have charge' := long_charge base high cap1
  refine .inr ⟨d.valid cap1,?_⟩
  unfold cap at cap0
  omega

theorem restore : ∃ s, i < s ∧ s ≤ T+2 ∧ Safe b a s (x s) ∧
    ∀ t, i < t → t ≤ s → 0 ≤ x t := by
  have base := d.watch.base
  have start := d.early
  by_cases early : ∃ t, i < t ∧ t ≤ T ∧ deficit b T x t < 0
  · obtain ⟨t,l,u,h⟩ := early
    obtain ⟨s,ls,us,neg,live⟩ := earliest l h
    have high : (↑(b*T : Nat):Int) ≤ x s := by unfold deficit at neg; omega
    refine ⟨s,ls,by omega,?_,?_⟩
    · have := Nat.mul_le_mul_left b (by omega : s ≤ T)
      unfold Safe
      omega
    intro j lj uj
    by_cases eq : j=s
    · rw [eq]; omega
    exact d.valid (d.control lj (by omega) (fun r l u => live _ l (by omega)))
  have live (j) (l : i < j) (u : j ≤ T) : 0 ≤ deficit b T x j :=
    Int.le_of_not_gt (fun neg => early ⟨j,l,u,neg⟩)
  have mid (j) (l : i < j) (u : j ≤ T) : 0 ≤ x j :=
    d.valid (d.control l u (fun r l u => live _ l (by omega)))
  have cost := d.cost
  rcases d.repair live with hit|⟨good,high⟩
  · unfold deficit at hit
    refine ⟨T+1,by omega,by omega,?_,?_⟩
    · rw [Safe,Nat.mul_succ]
      omega
    intro j l u
    by_cases eq : j=T+1
    · rw [eq]; omega
    exact mid _ l (by omega)
  unfold deficit at high
  refine ⟨T+2,by omega,Nat.le_refl _,?_,?_⟩
  · rw [Safe,Nat.mul_add,Nat.mul_two]
    omega
  intro j l u
  rcases (by omega : j ≤ T ∨ j=T+1 ∨ j=T+2) with h|h|h
  · exact mid _ l h
  · rwa [h]
  rw [h]; omega

end Drop
end Classification.General.PreHigh
