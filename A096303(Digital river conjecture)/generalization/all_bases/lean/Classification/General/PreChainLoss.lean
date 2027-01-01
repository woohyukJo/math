import Classification.General.PreChainSize

/-! Loss of image size along a finite partial function. Counting the same terminal vertices at each depth avoids any selection of longest paths. -/
namespace Classification.General.PreFast.Chain

variable {α β : Type} {P Q : α → Prop} {S : β → Prop} {R : α → β → Prop}
  {k m n t K H B N i j l u : Nat}

/-- A partial map whose vertices are specified by a predicate. -/
structure Graph (α : Type) where
  vertex : α → Prop
  step : α → α → Prop
  finite : Bounded vertex
  target : ∀ {x y}, vertex x → step x y → vertex y
  functional : ∀ {x y z}, vertex x → step x y → step x z → y=z

namespace Graph
variable (G : Graph α) {x y : α}

def reach : Nat → α → Prop
  | 0 => G.vertex
  | j+1 => fun y => ∃ x, reach j x ∧ G.step x y

def terminal (x : α) := ¬ ∃ y, G.step x y
def ends (K : Nat) (x : α) := G.reach K x ∧ G.terminal x

noncomputable def loss (K : Nat) := card G.vertex - card (G.reach K)

theorem valid (h : G.reach j x) : G.vertex x := by
  induction j generalizing x with
  | zero => exact h
  | succ j ih =>
    obtain ⟨y,h,e⟩ := h
    exact G.target (ih h) e

theorem fin (i : Nat) : Bounded (G.reach i) :=
  G.finite.sub (fun _ h => G.valid h)

theorem fewer (h : G.reach (i+1) x) : G.reach i x := by
  induction i generalizing x with
  | zero => exact G.valid h
  | succ i ih =>
    obtain ⟨y,m,e⟩ := h
    exact ⟨y,ih m,e⟩

theorem restrict (h : G.reach i x) (le : j≤i) : G.reach j x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact h
  | succ k ih => exact ih (G.fewer h)

/-- Every terminal vertex reachable in K steps is still present at
each earlier depth. It contributes no point to the next image. -/
theorem payment (le : i≤K) :
    card (G.reach (i+1))+card (G.ends K)≤card (G.reach i) := by
  let active := fun x => G.reach i x ∧ ¬G.terminal x
  have fin : Bounded active := (G.fin i).sub (fun _ h => h.1)
  have one : Fits (G.reach (i+1)) (card active) := by
    apply fin.cover.map (R:=G.step)
    · rintro y ⟨x,old,e⟩
      exact ⟨x,⟨old,fun bad => bad ⟨y,e⟩⟩,e⟩
    exact fun x h y z _ _ l r => G.functional (G.valid h.1) l r
  have other : Bounded (fun x => G.reach i x ∧ G.terminal x) :=
    (G.fin i).sub (fun _ h => h.1)
  have pay : card (G.ends K) ≤ card (fun x => G.reach i x ∧ G.terminal x) :=
    other.mono (fun x h => ⟨G.restrict h.1 le,h.2⟩)
  rw [Nat.add_comm]
  exact Nat.le_trans (Nat.add_le_add pay one.bound) ((G.fin i).split G.terminal)

theorem charge : K*card (G.ends K) ≤ G.loss K := by
  suffices all : ∀ i≤K, card (G.reach i)+i*card (G.ends K)≤card G.vertex by
    have := all K (Nat.le_refl _)
    unfold loss;omega
  intro i le
  induction i with
  | zero => rw [reach,Nat.zero_mul,Nat.add_zero];exact Nat.le_refl _
  | succ i ih =>
    have := ih (by omega)
    have := G.payment (by omega : i≤K)
    rw [Nat.succ_mul];omega

theorem monotone (le : i≤K) : G.loss i≤G.loss K :=
  Nat.sub_le_sub_left ((G.fin i).mono (Q:=G.reach K) (fun _ h => G.restrict h le)) _

theorem balance (K : Nat) : card (G.reach K)+G.loss K=card G.vertex :=
  Nat.add_sub_of_le (G.finite.mono (fun _ h => G.valid h))
end Graph

end Classification.General.PreFast.Chain
