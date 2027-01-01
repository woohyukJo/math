import Classification.General.WordReturn

/-! Continue the attached comparison. At a loss the time increases
by at least one, and the whole skipped interval remains nonnegative.
Thus an arbitrary number of interruptions is harmless. -/
namespace Classification.General.LowerWord
open ExitEval

variable {J : Job} {b start t s I η h : Nat} {p : Int} {x f : Nat → Int}

/-- Induction with a variable step on a finite clock interval. -/
theorem arrive {Good : Nat → Prop} (order : start ≤ s) (init : Good start)
    (step : ∀ t, start ≤ t → t < s → Good t → ∃ u, t < u ∧ u ≤ s ∧ Good u) :
    Good s := by
  have reach (k t : Nat) (l : start ≤ t) (u : t ≤ s) (size : s-t ≤ k) (good : Good t) :
      Good s := by
    induction k generalizing t with
    | zero => rwa [show s=t by omega]
    | succ k ih =>
      by_cases endpt : t=s
      · rwa [← endpt]
      obtain ⟨j,next,last,value⟩ := step t l (by omega) good
      exact ih j (by omega) last (by omega) value
  exact reach _ _ (Nat.le_refl _) order (Nat.le_refl _) init

def Following (x f : Nat → Int) (start η t : Nat) : Prop :=
  (∀ j, start ≤ j → j ≤ t → 0 ≤ x j) ∧ f t ≤ x t+η

theorem stay (mem : J ∈ roster) (deep : 4 ≤ h) (cut : s+J.b^3=J.b^h)
    (shift : η < J.b) (law : Repair J η p)
    (size : J.b^5+J.b ≤ I)
    (order : start ≤ s)
    (norm : Chart.Normal J.b (J.a+η) ⟨start,x start⟩ p)
    (pos : 0 ≤ x start) (init : f start ≤ x start+η)
    (positive : ∀ j, start ≤ j → j < I → j ≤ s → 0 ≤ x j)
    (below : ∀ j, start ≤ j → j ≤ s → x j < ↑(J.b^h : Nat))
    (steps : ∀ j, start ≤ j → j < s → 0 ≤ x j →
      x (j+1) = Chart.positive J.b (J.a+η) j (x j).toNat)
    (path : ∀ j, j < s → Edge J j (f j) (f (j+1)))
    (label : ∀ j ≤ s, Chart.Normal J.b J.a ⟨j,f j⟩ p)
    (endpt : (s:Int) < f s+↑(J.b^5 : Nat)) :
    Following x f start η s := by
  have hb := base mem
  have base2 : 2 ≤ J.b := by omega
  have first : Following x f start η start :=
    ⟨fun j l u => by rwa [show j=start by omega],init⟩
  apply arrive order first
  intro t lo live current
  obtain ⟨all,attached⟩ := current
  by_cases next : f (t+1) ≤ x (t+1)+η
  · have safe : 0 ≤ x (t+1) := by
      by_cases small : t+1 < I
      · exact positive _ (by omega) small live
      have bound : (↑(t+1 : Nat) : Int) < f (t+1)+↑(J.b^5 : Nat) := by
        by_cases finish : t+1=s
        · rwa [finish]
        exact (path (t+1) (by omega)).start_bound.2
      omega
    refine ⟨t+1,Nat.lt_succ_self _,live,?_,next⟩
    intro j l u
    by_cases eq : j=t+1
    · rwa [eq]
    exact all j l (by omega)
  have actual (j : Nat) (l : start ≤ j) (u : j ≤ t) :
      Chart.Normal J.b (J.a+η) ⟨j,x j⟩ p := by
    induction j with
    | zero => rwa [show 0=start by omega]
    | succ j ih =>
      by_cases enter : j+1=start
      · rwa [enter]
      have prev : start ≤ j := by omega
      have high := all j prev (by omega)
      exact positive_next base2 (ih prev (by omega)) high (steps j prev (by omega) high)
  obtain ⟨u,lt,last,keep,safe⟩ := repair mem deep cut shift law
    (fun j l h => steps j (by omega) h) path (label t (by omega))
    (actual t lo (Nat.le_refl _)) live (all _ lo (Nat.le_refl _))
    (below _ lo (by omega)) attached (by omega)
  refine ⟨u,lt,Nat.le_of_lt last,?_,keep⟩
  intro j l h
  by_cases before : j ≤ t
  · exact all _ l before
  exact safe _ (by omega) h

end Classification.General.LowerWord
