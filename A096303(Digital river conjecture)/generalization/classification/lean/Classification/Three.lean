import Classification.Reduction

namespace Classification

/-- Three positive, pairwise disjoint representatives cover all permitted starts. -/
def ExactlyThree (b e : Nat) := ∃ x y z, 0<x ∧ 0<y ∧ 0<z ∧
  ¬Meet b e x y ∧ ¬Meet b e x z ∧ ¬Meet b e y z ∧
  ∀ t, Permitted e t → Meet b e t x ∨ Meet b e t y ∨ Meet b e t z

/-- Both bases eight and ten have cycle representatives at 0, 1, 3. -/
theorem CycleTable.three {m b e n : Nat} {l : Nat → Nat}
    (table : CycleTable m l n) (size : 3<m)
    (d₁ : l 0≠l 1) (d₂ : l 0≠l 3) (d₃ : l 1≠l 3)
    (all : ∀ r : Fin m, l r.val=l 0 ∨ l r.val=l 1 ∨ l r.val=l 3)
    (cycles : ExactCycles b m e) : ExactlyThree b e := by
  have iffLabels (u v : Nat) (hu : Permitted e u) (hv : Permitted e v) :
      Meet b e u v ↔ l ((u+e)%m)=l ((v+e)%m) :=
    (cycles u v hu hv).trans (table.cycle (by omega) _ _)
  obtain ⟨x,hx,ex⟩ := labelWitness (m:=m) e 0 (by omega)
  obtain ⟨y,hy,ey⟩ := labelWitness (m:=m) e 1 (by omega)
  obtain ⟨z,hz,ez⟩ := labelWitness (m:=m) e 3 size
  refine ⟨x,y,z,hx,hy,hz,?_,?_,?_,?_⟩
  · rw [iffLabels _ _ (.inr hx) (.inr hy),ex,ey];exact d₁
  · rw [iffLabels _ _ (.inr hx) (.inr hz),ex,ez];exact d₂
  · rw [iffLabels _ _ (.inr hy) (.inr hz),ey,ez];exact d₃
  intro t ht
  rw [iffLabels _ _ ht (.inr hx),iffLabels _ _ ht (.inr hy),iffLabels _ _ ht (.inr hz),ex,ey,ez]
  exact all ⟨_,Nat.mod_lt _ (by omega)⟩

theorem octalCountOfCycles {e : Nat} (cycles : ExactCycles 8 7 e) : ExactlyThree 8 e :=
  table8.three (by decide) (by decide) (by decide) (by decide) (by decide) cycles

theorem decimalCountOfCycles {e : Nat} (cycles : ExactCycles 10 9 e) : ExactlyThree 10 e :=
  table10.three (by decide) (by decide) (by decide) (by decide) (by decide) cycles

end Classification
