import Classification.General.PreNetSpread

/-! Counting bad offsets by finite covers. No decidability of the eventual success property is assumed. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

open Classical in
noncomputable def bit (P : Prop) : Nat := if P then 1 else 0

noncomputable def count (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => count P n + bit (P n)

variable {P Q : Nat → Prop}

private theorem option {p q : Prop} (h : ¬p → q) : p ∨ q := by
  by_cases hp : p
  · exact .inl hp
  exact .inr (h hp)

theorem yes (h : P i) : bit (P i) = 1 := by simp [bit,h]
theorem bit_le {a c : Prop} (imp : a → c) : bit a ≤ bit c := by
  unfold bit; split <;> split <;> simp_all
theorem bit_small (a : Prop) : bit a ≤ 1 := by unfold bit;split <;>omega

theorem join (P : Nat → Prop) (m n : Nat) :
    count P (m+n)=count P m+count (fun i => P (m+i)) n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [← Nat.add_assoc,count,ih,Nat.add_assoc];rfl

theorem mono (h : ∀ i < n, P i → Q i) : count P n ≤ count Q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [count,count];exact Nat.add_le_add (ih (fun i l => h i (by omega))) (bit_le (h _ (by omega)))

theorem count_le (P : Nat → Prop) (n : Nat) : count P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [count];exact Nat.add_le_add ih (bit_small _)

theorem full_count (h : ∀ i < n, P i) : count P n=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,yes (h _ (Nat.le_refl _)),ih (fun _ l => h _ (by omega))]

theorem cover (P : Nat → Prop) (n : Nat) :
    ∃ xs : List Nat, xs.length=count P n ∧ ∀ i<n, P i → i∈xs := by
  induction n with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ n ih =>
    obtain ⟨xs,len,all⟩ := ih
    by_cases atN : P n
    · refine ⟨n::xs,by rw [List.length_cons,count,len,yes atN],?_⟩
      intro i l yes
      exact List.mem_cons.mpr (option (fun ne => all _ (by omega) yes))
    exact ⟨xs,by simp [count,bit,atN,len],fun i l yes => all _ (by
      have ne : i≠n := by rintro rfl;contradiction
      omega) yes⟩

theorem count_union (P Q : Nat → Prop) (n : Nat) :
    count (fun v => P v ∨ Q v) n ≤ count P n + count Q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have localLe : bit (P n ∨ Q n) ≤ bit (P n)+bit (Q n) := by
      by_cases p : P n
      · rw [yes p];have := bit_small (P n ∨ Q n);omega
      simp [p]
    simp only [count]
    omega

theorem singleton (a n : Nat) : count (fun t => t=a) n ≤ 1 := by
  suffices count (fun t => t=a) n = bit (a<n) by rw [this]; exact bit_small _
  induction n with
  | zero => simp [count,bit]
  | succ n ih =>
    rw [count,ih]
    unfold bit;split <;> split <;> split <;> omega

theorem of_list {xs : List Nat} (all : ∀ i<n, P i → i∈xs) : count P n ≤ xs.length := by
  induction xs generalizing P with
  | nil =>
    by_cases hn : n=0
    · subst n;exact Nat.le_refl _
    have aux : ∀ m ≤ n, count P m=0 := by
      intro m
      induction m with
      | zero => intro;rfl
      | succ m ih =>
        intro le
        have empty : ¬P m := fun v => List.not_mem_nil (all _ le v)
        simp [count,ih (by omega),bit,empty]
    rw [aux _ (Nat.le_refl _)]
    exact Nat.le_refl _
  | cons a xs ih =>
    have u := ih (P:=fun i => P i ∧ i≠a) (fun i l h =>
      (List.mem_cons.mp (all _ l h.1)).resolve_left h.2)
    have le := mono (P:=P) (Q:=fun i => i=a ∨ P i ∧ i≠a)
      (n:=n) (fun i _ h => option (fun ne => ⟨h,ne⟩))
    rw [List.length_cons]
    exact Nat.le_trans le (Nat.le_trans (count_union _ _ _) (by
      have := singleton a n
      omega))

theorem fall.count_le (small : fall n k P) : k*count P n ≤ n := by
  obtain ⟨xs,low,all⟩ := small
  exact Nat.le_trans (Nat.mul_le_mul_left _ (of_list all)) low

end Classification.General.PreNearby.Spread
