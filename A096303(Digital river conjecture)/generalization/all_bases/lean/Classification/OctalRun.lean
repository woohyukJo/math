import Classification.OctalLocal

namespace Classification.Octal.Window
variable {p : Data} {s : Scale p} {i x a u : Nat}

theorem runSound {n : Nat} {f : Nat → Nat → Bool} (room : 12288≤8^s.h)
    (lim : i+n≤8192) (g : run p.a f n i x=true)
    (hit : O.Reaches (Clock.drift O s.h p.a) u (point s.h i x)) :
    ∃ j y, f j y=true ∧ O.Reaches (Clock.drift O s.h p.a) u (point s.h j y) := by
  induction n generalizing i x with
  | zero => exact ⟨i,x,g,hit⟩
  | succ n ih =>
    rw [run] at g
    split at g
    next small =>
      obtain ⟨costOk,next⟩ := Bool.and_eq_true _ _ |>.mp g
      have eq := localStep room s.fits (by omega : i<8192) small (of_decide_eq_true costOk)
      exact ih (i:=i+1) (by omega) next (O.reachTrans hit ⟨1,eq⟩)
    exact ⟨i,x,g,hit⟩

theorem endpointSound (room : 12288≤8^s.h)
    (g : endpoint p.a i x=true)
    (hit : O.Reaches (Clock.drift O s.h p.a) u (point s.h i x)) : Marks s u := by
  have h (t w : Nat) (time : i+t=8192) (out : x=12288+w) : Hit s u t w := by
    rw [endEq room time out] at hit
    exact hit
  unfold Marks
  unfold endpoint at g
  split <;> rename_i ha
  · rw [if_pos ha] at g
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at g
    rcases g with (g|g)|g
    · exact .inl (h _ _ (by omega) (by omega))
    · exact .inr (.inl (h _ _ (by omega) (by omega)))
    exact .inr (.inr (h _ _ (by omega) (by omega)))
  rw [if_neg ha] at g
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at g
  rcases g with (g|g)|g
  · exact .inl (h _ _ (by omega) (by omega))
  · exact .inr (.inl (h _ _ (by omega) (by omega)))
  exact .inr (.inr (h _ _ (by omega) (by omega)))

theorem segment {n j : Nat} {L : List Nat} (room : 12288≤8^s.h)
    (lim : i+n≤8192) (g : run p.a (arrives j L) n i x=true)
    (hit : O.Reaches (Clock.drift O s.h p.a) u (point s.h i x)) :
    ∃ y∈L, O.Reaches (Clock.drift O s.h p.a) u (point s.h j y) := by
  obtain ⟨k,y,check,reach⟩ := runSound room lim g hit
  simp only [arrives,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at check
  rw [check.1] at reach
  exact ⟨y,check.2,reach⟩


end Classification.Octal.Window
