import Classification.General.PreNetTally

/-! Finite covers of predicates. Minimal cover length gives a cardinality without decidable membership or a fixed ambient type of indices. -/
namespace Classification.General.PreFast.Chain

variable {α β : Type} {P Q : α → Prop} {S : β → Prop} {R : α → β → Prop}
  {k m n t K H B N i j l u : Nat}

def Fits (P : α → Prop) (n : Nat) := ∃ xs : List α, xs.length≤n ∧ ∀ x, P x → x∈xs
def Bounded (P : α → Prop) := ∃ n, Fits P n

theorem Fits.mono (fit : Fits P n) (more : n≤m) (sub : ∀ x, Q x → P x) : Fits Q m := by
  obtain ⟨xs,l,mem⟩ := fit
  exact ⟨xs,by omega,fun x q => mem x (sub x q)⟩

theorem Fits.one (uniq : ∀ x y, P x → P y → x=y) : Fits P 1 := by
  by_cases yes : ∃ x, P x
  · obtain ⟨x,hx⟩ := yes
    exact ⟨[x],Nat.le_refl _,fun y hy => by rw [uniq y x hy hx];simp⟩
  exact ⟨[],by simp,fun x p => (yes ⟨x,p⟩).elim⟩

theorem Fits.add (left : Fits P n) (right : Fits Q m) : Fits (fun x => P x ∨ Q x) (n+m) := by
  obtain ⟨xs,l,mem⟩ := left
  obtain ⟨ys,j,hit⟩ := right
  refine ⟨xs++ys,by rw [List.length_append];omega,?_⟩
  intro x h
  exact List.mem_append.mpr (h.imp (mem x) (hit x))

theorem least (h : Bounded P) : ∃ n, Fits P n ∧ ∀ m, Fits P m → n≤m := by
  obtain ⟨n,a⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases better : ∃ m<n, Fits P m
    · obtain ⟨m,lt,u⟩ := better
      exact ih m lt u
    exact ⟨n,a,fun m b => Nat.le_of_not_gt (fun l => better ⟨m,l,b⟩)⟩

open Classical in
noncomputable def card (P : α → Prop) := if h : Bounded P then choose (least h) else 0

theorem Bounded.cover (h : Bounded P) : Fits P (card P) := by
  rw [card,dif_pos h]
  exact (Classical.choose_spec (least h)).1

theorem Bounded.sub (h : Bounded P) (inc : ∀ x, Q x → P x) : Bounded Q :=
  ⟨_,h.cover.mono (Nat.le_refl _) inc⟩

theorem Fits.bound (h : Fits P n) : card P≤n := by
  have fin : Bounded P := ⟨n,h⟩
  rw [card,dif_pos fin]
  exact (Classical.choose_spec (least fin)).2 n h

theorem Bounded.mono (h : Bounded P) (inc : ∀ x, Q x → P x) : card Q≤card P :=
  (h.cover.mono (Nat.le_refl _) inc).bound

theorem Fits.product (fit : Fits P n)
    (maps : ∀ y, S y → ∃ x, P x ∧ R x y)
    (localBound : ∀ x, P x → Fits (fun y => S y ∧ R x y) k) : Fits S (n*k) := by
  obtain ⟨xs,len,mem⟩ := fit
  suffices all : ∀ us : List α, Fits (fun y => S y ∧ ∃ x∈us, P x ∧ R x y) (us.length*k) by
    apply (all xs).mono (Nat.mul_le_mul_right _ len)
    intro y ok
    obtain ⟨x,p,r⟩ := maps y ok
    exact ⟨ok,x,mem x p,p,r⟩
  intro us
  induction us with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x us ih =>
    have next : Fits (fun y => S y ∧ P x ∧ R x y) k := by
      by_cases h : P x
      · exact (localBound x h).mono (Nat.le_refl _) (fun _ z => ⟨z.1,z.2.2⟩)
      exact ⟨[],by simp,by simp [h]⟩
    apply (ih.add next).mono (by rw [List.length_cons,Nat.succ_mul];exact Nat.le_refl _)
    rintro y ⟨s,z,belongs,p,r⟩
    rcases List.mem_cons.mp belongs with same|tail
    · subst z;exact .inr ⟨s,p,r⟩
    exact .inl ⟨s,z,tail,p,r⟩

theorem Fits.map (fit : Fits P n) (maps : ∀ y, S y → ∃ x, P x ∧ R x y)
    (one : ∀ x, P x → ∀ y z, S y → S z → R x y → R x z → y=z) : Fits S n := by
  have h := fit.product maps (k:=1) (fun x p => Fits.one
    (fun y z a b => one x p y z a.1 b.1 a.2 b.2))
  rwa [Nat.mul_one] at h

theorem divide (xs : List α) (P : α → Prop) :
    ∃ us vs : List α, us.length+vs.length=xs.length ∧
      ∀ x∈xs, (P x → x∈us) ∧ (¬P x → x∈vs) := by
  induction xs with
  | nil => exact ⟨[],[],by simp⟩
  | cons x xs ih =>
    obtain ⟨us,vs,l,mem⟩ := ih
    by_cases h : P x
    · refine ⟨x::us,vs,by simp only [List.length_cons];omega,?_⟩
      intro y p
      rcases List.mem_cons.mp p with same|tail
      · subst y;simp [h]
      exact ⟨fun ok => List.mem_cons.mpr (.inr ((mem y tail).1 ok)),(mem y tail).2⟩
    refine ⟨us,x::vs,by simp only [List.length_cons];omega,?_⟩
    intro y p
    rcases List.mem_cons.mp p with same|tail
    · subst y;simp [h]
    exact ⟨(mem y tail).1,fun no => List.mem_cons.mpr (.inr ((mem y tail).2 no))⟩

theorem Bounded.split (h : Bounded P) (Q : α → Prop) :
    card (fun x => P x ∧ Q x)+card (fun x => P x ∧ ¬Q x) ≤ card P := by
  obtain ⟨xs,l,mem⟩ := h.cover
  obtain ⟨us,vs,num,part⟩ := divide xs Q
  have yes : Fits (fun x => P x ∧ Q x) us.length :=
    ⟨us,Nat.le_refl _,fun x g => (part x (mem x g.1)).1 g.2⟩
  have no : Fits (fun x => P x ∧ ¬Q x) vs.length :=
    ⟨vs,Nat.le_refl _,fun x g => (part x (mem x g.1)).2 g.2⟩
  exact Nat.le_trans (Nat.add_le_add yes.bound no.bound) (by omega)

theorem interval (lo hi : Nat) : Fits (fun j => lo≤j ∧ j<hi) (hi-lo) := by
  refine ⟨List.range' lo (hi-lo),by simp,?_⟩
  intro j h
  rw [List.mem_range'_1]
  omega

theorem full (n : Nat) : card (fun j => j<n)=n := by
  have high : Fits (fun j => j<n) n := ⟨List.range n,by simp,by simp⟩
  obtain ⟨xs,l,mem⟩ := Bounded.cover (show Bounded (fun j => j<n) from ⟨n,high⟩)
  have a := PreNearby.Spread.of_list (P:=fun j => j<n) (n:=n)
    (fun i _ h => mem i h)
  rw [PreNearby.Spread.full_count (fun _ h => h)] at a
  have := high.bound
  omega

end Classification.General.PreFast.Chain
