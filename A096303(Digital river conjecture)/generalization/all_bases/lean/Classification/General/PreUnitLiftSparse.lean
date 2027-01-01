import Classification.General.PreUnitLiftLaw

/-! Finite unions of exceptional sets. The power-size constant is
chosen before the launch height and can be enlarged. -/
namespace Classification.General.PreUnitLift
open HeightRows

variable {b C D i v : Nat} {A B : Nat → Prop}

theorem subset (thin : Negligible b B) (incl : ∀ v, A v → B v) : Negligible b A := by
  intro k pos
  obtain ⟨N,cover⟩ := thin k pos
  refine ⟨N,?_⟩
  intro base t p size long
  obtain ⟨xs,fits,all⟩ := cover base t p size long
  exact ⟨xs,fits,fun v l u bad => all v l u (incl v bad)⟩

theorem bounded (b M : Nat) : Negligible b (fun v => v < M) := by
  intro k _
  refine ⟨k*M,?_⟩
  intro base t p _ long
  have := Nat.le_mul_of_pos_right (k*M) (by omega : 0 < p+1)
  exact ⟨List.range M,by rw [List.length_range]; omega,fun _ _ _ lt => List.mem_range.mpr lt⟩

theorem union (left : Negligible b A) (right : Negligible b B) :
    Negligible b (fun v => A v ∨ B v) := by
  intro k pos
  obtain ⟨m,X⟩ := left (2*k) (by omega)
  obtain ⟨n,Y⟩ := right (2*k) (by omega)
  refine ⟨m+n,?_⟩
  intro base t p size long
  rw [Nat.add_mul] at long
  obtain ⟨xs,lx,cx⟩ := X base t p size (by omega)
  obtain ⟨ys,ly,cy⟩ := Y base t p size (by omega)
  rw [Nat.mul_assoc] at lx ly
  refine ⟨xs++ys,by rw [List.length_append,Nat.mul_add]; omega,?_⟩
  intro v l u bad
  exact List.mem_append.mpr (bad.imp (cx v l u) (cy v l u))

/-- Uniformity across finitely many groups, prices or tags. -/
theorem gather (N : Nat) (P : Nat → Nat → Nat → Prop)
    (mono : ∀ i, ∀ {c d v : Nat}, c ≤ d → P i c v → P i d v)
    (each : ∀ i < N, ∃ C, Negligible b fun v => ¬ P i C v) :
    ∃ C, Negligible b fun v => ¬ ∀ i < N, P i C v := by
  induction N with
  | zero =>
    exact ⟨0,subset (bounded b 0) (fun _ bad => False.elim (bad (by intros; omega)))⟩
  | succ n ih =>
    obtain ⟨c,first⟩ := ih (fun i hi => each i (by omega))
    obtain ⟨d,last⟩ := each n (Nat.lt_succ_self _)
    refine ⟨c+d,subset (union first last) ?_⟩
    intro v bad
    by_cases fail : ∀ i < n, P i c v
    · right
      intro yes
      apply bad
      intro i hi
      by_cases eq : i=n
      · subst i
        exact mono n (Nat.le_add_left _ _) yes
      exact mono i (Nat.le_add_right _ _) (fail i (by omega))
    exact Or.inl fail

theorem threshold {x : Nat} (le : C ≤ D) (size : D*(v+1) ≤ x) : C*(v+1) ≤ x :=
  Nat.le_trans (Nat.mul_le_mul_right _ le) size

end Classification.General.PreUnitLift
