import Classification.Six.Lag
import Classification.Six.Exit

namespace Classification.Six

variable {n i j k x y z : Nat}

/-- An uninterrupted portion of the excess above three sixths,
    bounded above by the remaining three sixths. -/
inductive Strip (n : Nat) : Nat → Nat → Nat → Nat → Prop
  | start {i x} (small : x<3*6^n) : Strip n i x i x
  | step {i x j y z} (past : Strip n i x j y) (eq : z+R.s j=y+R.s y+1)
      (small : z<3*6^n) : Strip n i x (j+1) z

theorem Strip.path (g : Strip n i x j y) : Path 1 i x j y := by
  induction g with
  | start => exact .refl _ _
  | step _ eq _ ih => exact ih.trans (.step eq (.refl _ _))

theorem Strip.top (g : Strip n i x j y) : y<3*6^n := by
  cases g <;> assumption

theorem Strip.cut (g : Strip n i x j y) (lo : i≤k) (hi : k≤j) :
    ∃ z, Strip n i x k z ∧ Strip n k z j y := by
  induction g with
  | start h =>
    rw [show k=i by omega]
    exact ⟨x,.start h,.start h⟩
  | @step t v u past eq h ih =>
    by_cases e : k=t+1
    · subst k;exact ⟨u,.step past eq h,.start h⟩
    obtain ⟨z,b,r⟩ := ih (by omega)
    exact ⟨z,b,.step r eq h⟩

theorem Strip.unique (g : Strip n i x j y) (p : Path 1 i x j z) : y=z := by
  induction p generalizing y with
  | refl =>
    cases g with
    | start => rfl
    | step past _ _ => have := past.path.order;omega
  | @step t v w l u eq r ih =>
    have := r.order
    obtain ⟨a,b,d⟩ := g.cut (Nat.le_succ t) (by omega : t+1≤l)
    have same : a=w := by
      cases b with
      | step past e _ =>
        have h := fromPath past.path
        rw [h.same rfl] at e;omega
    subst a
    exact ih d

theorem Strip.noHit (g : Strip n i x j y) (tag : Tagged 1 1 0 i x) (big : 2≤n)
    (finish : 3*6^n≤j) (time : i≤3*6^n) : x<i := by
  by_cases low : x<i
  · exact low
  have align : 36 ∣ 3*6^n := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 6 big) _
  obtain ⟨t,v,lim,hit,p⟩ := exit (by unfold Mode;decide : Mode 1 1) tag align time
    (by omega)
  obtain ⟨z,b,_⟩ := g.cut p.order (by omega)
  have := b.unique p
  have := b.top
  omega

theorem Strip.append (g : Strip n i x j y) (r : Strip n j y k z) : Strip n i x k z := by
  induction r with
  | start => exact g
  | step _ eq sm ih => exact .step ih eq sm

theorem Strip.lag (g : Strip n i x j y) (tag : Tagged 1 1 0 i x) (big : 2≤n)
    (time : j≤6^n) (tail : Strip n j y k z) (finish : 3*6^n≤k) :
    Lag i x j y := by
  induction g with
  | start => exact .start tag
  | @step t v w past eq sm ih =>
    have b : Strip n t v (t+1) w := .step (.start past.top) eq sm
    have test := (b.append tail).noHit (past.path.tag tag) big finish (by omega)
    apply Lag.step (ih (by omega) (b.append tail)) test (Nat.le_of_eq eq)
    have := residue t
    have := residue v
    unfold phase;omega

theorem Strip.squeeze (big : 18≤n) (g : Strip n i x (6^(n+1)) y)
    (tag : Tagged 1 1 0 i x) (init : i=0 ∨ x≤5*n+20) : y<2*6^n := by
  have grow : 300*n+600<6^n := Reverse.growth R _ (by omega)
  have finish : 3*6^n≤6^(n+1) := by rw [Nat.pow_succ'];omega
  have small : x≤5*n+20 := by
    rcases init with e|e
    · subst i;have := g.noHit tag (by omega) finish (by omega);omega
    exact e
  by_cases late : 6^n≤i
  · exact afterGap (by unfold Kind;decide : Kind 1 0) rfl big late (Nat.le_refl _)
      (by omega) tag (fromPath g.path)
  obtain ⟨z,b,r⟩ := g.cut (by omega : i≤6^n) (by omega)
  have h := third (by omega) small (b.lag tag (by omega) (Nat.le_refl _) r finish)
  exact afterGap (by unfold Kind;decide : Kind 1 0) rfl big (Nat.le_refl _) (Nat.le_refl _)
    (by omega) (b.path.tag tag) (fromPath r.path)

end Classification.Six
