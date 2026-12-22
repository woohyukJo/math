import Classification.Decimal.Local
import Classification.Decimal.Merge

namespace Classification.Decimal.Window
variable {s : Scale} {i x u : Nat}

theorem runSound {n : Nat} {f : Nat → Nat → Bool} (room : 20000≤10^s.h)
    (lim : i+n≤10000) (g : run f n i x=true)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h i x)) :
    ∃ j y, f j y=true ∧ D.Reaches (Clock.drift D s.h 2) u (point s.h j y) := by
  induction n generalizing i x with
  | zero => exact ⟨i,x,g,hit⟩
  | succ n ih =>
    rw [run] at g
    split at g
    next small =>
      obtain ⟨costOk,next⟩ := Bool.and_eq_true _ _ |>.mp g
      have eq := localStep room s.large (by omega : i<10000) small (of_decide_eq_true costOk)
      exact ih (i:=i+1) (by omega) next (D.reachTrans hit ⟨1,eq⟩)
    exact ⟨i,x,g,hit⟩

theorem endpointSound (room : 20000≤10^s.h)
    (g : endpoint i x=true)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h i x)) : Marks s u := by
  have h (t w : Nat) (time : i+t=10000) (out : x=20000+w) : Hit s u t w := by
    rw [endEq room time out] at hit
    exact hit
  simp only [endpoint,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at g
  rcases g with ((((g|g)|g)|g)|g)|g
  · exact .inl (h 672 0 (by omega) (by omega))
  · exact .inr (.inl (h 742 3 (by omega) (by omega)))
  · exact .inr (.inr (.inl (h 744 10 (by omega) (by omega))))
  · exact .inr (.inr (.inr (.inl (h 746 16 (by omega) (by omega)))))
  · exact .inr (.inr (.inr (.inr (.inl (h 747 3 (by omega) (by omega))))))
  · exact .inr (.inr (.inr (.inr (.inr (h 762 6 (by omega) (by omega))))))

theorem segment {n j : Nat} {L : List Nat} (room : 20000≤10^s.h)
    (lim : i+n≤10000) (g : run (arrives j L) n i x=true)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h i x)) :
    ∃ y∈L, D.Reaches (Clock.drift D s.h 2) u (point s.h j y) := by
  obtain ⟨k,y,check,reach⟩ := runSound room lim g hit
  simp only [arrives,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at check
  rw [check.1] at reach
  exact ⟨y,check.2,reach⟩


end Classification.Decimal.Window
