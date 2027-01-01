import Classification.General.PreChainLoss

/-! Telescoping bounds with an arbitrary starting order. A small loss occurs in every sufficiently long multiplicative interval. -/
namespace Classification.General.PreFast.Chain

variable {α β : Type} {P Q : α → Prop} {S : β → Prop} {R : α → β → Prop}
  {k m n t K H B N i j l u : Nat}

/-- The graph at a new order has at most u exceptional vertices.
Each other vertex comes from a vertex surviving K transitions. -/
def Link (G F : Graph α) (K u : Nat) :=
  card F.vertex ≤ card (G.reach K)+u

theorem link {G F : Graph α} {f : α → Prop} {J : α → α → Prop}
    (families : Fits f u)
    (all : ∀ y, F.vertex y → f y ∨ ∃ x, G.reach K x ∧ J x y)
    (one : ∀ x, G.reach K x → ∀ y z, F.vertex y → F.vertex z → J x y → J x z → y=z) :
    Link G F K u := by
  let fresh := fun y => F.vertex y ∧ ¬f y
  have fit : Fits fresh (card (G.reach K)) := by
    apply (G.fin K).cover.map (R:=J)
    · exact fun y h => (all y h.1).resolve_left h.2
    exact fun x h y z a b => one x h y z a.1 b.1
  have enough : Fits F.vertex (card (G.reach K)+u) := by
    apply (fit.add families).mono (Nat.le_refl _)
    intro y h
    by_cases member : f y
    · exact .inr member
    exact .inl ⟨h,member⟩
  exact enough.bound

structure Budget (V z : Nat → Nat) (u H : Nat) : Prop where
  move : ∀ i≥H, V (i+1)+z i ≤ V i+u

theorem budget {G : Nat → Graph α} (edges : ∀ i≥H, Link (G i) (G (i+1)) K u) :
    Budget (fun i => card (G i).vertex) (fun i => (G i).loss K) u H := by
  constructor
  intro i hi
  have bound := edges i hi
  unfold Link at bound
  have := (G i).balance K
  omega

open PreNearby.Spread

variable {V z : Nat → Nat}
namespace Budget
variable (b : Budget V z u H)
include b

theorem small (low : H≤l) : ∃ i≥l, i≤l+V l ∧ z i≤u := by
  apply Classical.byContradiction
  intro none
  have paid (j : Nat) (le : j≤V l+1) : V (l+j)+j ≤ V l := by
    induction j with
    | zero => simp
    | succ j ih =>
      have old := ih (by omega)
      have fee := b.move (l+j) (by omega)
      have : u<z (l+j) := Nat.lt_of_not_ge (fun h => none ⟨l+j,by omega,by omega,h⟩)
      rw [← Nat.add_assoc l j];omega
  have := paid (V l+1) (Nat.le_refl _);omega

theorem potential (low : H≤i) : V i ≤ V H+i*u := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le low
  clear low
  induction j with
  | zero => simp
  | succ j ih =>
    have := b.move (H+j) (by omega)
    rw [← Nat.add_assoc,Nat.succ_mul];omega

theorem rare {P : Nat → Prop} (pay : ∀ i≥H, P i → B≤z i) (n : Nat) :
    B*count P n≤B*H+V H+n*u := by
  by_cases tiny : n≤H
  · have := Nat.mul_le_mul_left B (Nat.le_trans (count_le P n) tiny)
    omega
  suffices all : ∀ i≥H, V i+B*count P i ≤ B*H+V H+i*u by
    have := all n (by omega);omega
  intro i low
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le low
  clear low
  induction j with
  | zero =>
    rw [Nat.add_zero]
    have := Nat.mul_le_mul_left B (count_le P H);omega
  | succ j ih =>
    have move := b.move (H+j) (by omega)
    rw [← Nat.add_assoc,count,Nat.mul_add,Nat.succ_mul]
    by_cases yes : P (H+j)
    · rw [PreNearby.Spread.yes yes,Nat.mul_one]
      have := pay (H+j) (by omega) yes;omega
    have zero : bit (P (H+j))=0 := by simp [bit,yes]
    rw [zero,Nat.mul_zero];omega
end Budget

end Classification.General.PreFast.Chain
