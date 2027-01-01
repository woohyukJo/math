import Classification.General.PreTrackPivot

/-! A wait may change its level. Every such change advances the
absolute clock and the new watched level is no smaller. The only
way to wait at the final target is to approach it at the chosen order. -/
namespace Classification.General.PreTrack

def Arrival (b n m C d : Nat) (x : Nat → Int) :=
  C ≤ b^n ∧ (C=b^n → d=(meshExtra b+23)) ∧ MatchedAt b m C d x

variable {b g a n m C d t i j : Nat} {p : Int} {x : Nat → Int}

namespace Mission
variable (run : Mission b g a n m p x)
include run

private theorem finishWait (watch : Waiting b n t C d x)
    (low : ∀ s, t ≤ s → s < C → x s < ↑(b*C:Nat)) :
    Arrival b n m C d x := by
  have pos := watch.pos
  refine ⟨watch.stop,watch.last,watch.deep,watch.aligned,by intro; omega,?_⟩
  unfold offset
  rw [Nat.add_zero]
  by_cases high : ↑(b*C:Nat) ≤ x C
  · omega
  have before (s : Nat) (l : t ≤ s) (u : s ≤ C) : x s < ↑(b*C:Nat) := by
    by_cases eq : s=C
    · rw [eq]; omega
    exact low s l (by omega)
  have size := safe_size run.price.base (by have := watch.deep; omega : 24 ≤ d+1)
  have bound : Reverse.Bounded b (-↑(b-1:Nat)-↑a) (floor b (d+1)) (radius b (d+1)) :=
    reverse run.price.base run.price.cost (by unfold floor; omega)
  have := run.held watch.aligned pos watch.stop watch.inside watch.time before watch.near
    bound (by omega)
  unfold deficit at this
  omega

theorem wait (watch : Waiting b n t C d x) :
    ∃ Y k, C ≤ Y ∧ Arrival b n m Y k x := by
  suffices loop : ∀ h, b^n ≤ t+h → ∃ Y k, C ≤ Y ∧ Arrival b n m Y k x from
    loop (b^n) (by omega)
  intro h
  induction h using Nat.strongRecOn generalizing t C d with
  | ind h ih =>
    intro left
    by_cases earlier : ∃ s, t ≤ s ∧ s < C ∧ ↑(b*C:Nat) ≤ x s
    · obtain ⟨s,l,r,over⟩ := earlier
      obtain ⟨k,U,more,next⟩ := run.fall watch l r over
      have := watch.stop
      obtain ⟨Y,i,le,arr⟩ := ih (h-1) (by omega) next (by omega)
      exact ⟨Y,i,Nat.le_trans more le,arr⟩
    exact ⟨C,d,Nat.le_refl _,run.finishWait watch
      (fun s l r => Int.lt_of_not_ge (fun bad => earlier ⟨s,l,r,bad⟩))⟩

/-- A hit or a close approach in the last short cell starts a
wait at its right boundary. -/
theorem approach (w : MatchedAt b m C d x) (pos : 1 ≤ j)
    (time : t ≤ j*b^(meshExtra b+23)) (late : (j-1)*b^(meshExtra b+23) ≤ t) (stop : C+j*b^(meshExtra b+23) ≤ b^n)
    (high : ↑(j*b^(meshExtra b+24):Nat) ≤ offset b C x t+↑(gap b a g)) :
    ∃ Y k, C < Y ∧ Arrival b n m Y k x := by
  have base := run.price.hb
  have width := run.price.width
  have len := Nat.mul_pos (by omega : 0 < j) (Nat.pow_pos (n:=(meshExtra b+23)) (by omega : 0 < b))
  have prev : (j-1)*b^(meshExtra b+23)+b^(meshExtra b+23)=j*b^(meshExtra b+23) := by rw [← Nat.succ_mul,show (j-1).succ=j by omega]
  have eq : b*(C+j*b^(meshExtra b+23))=b*C+j*b^(meshExtra b+24) := by rw [Nat.mul_add,Nat.mul_left_comm b j,
    Nat.pow_succ' (n:=(meshExtra b+23))]
  have watch : Waiting b n (C+t) (C+j*b^(meshExtra b+23)) (meshExtra b+23) x := by
    refine ⟨by omega,Nat.le_refl _,Nat.dvd_add w.divides (Nat.dvd_mul_left _ _),
      by omega,by omega,stop,fun _ => rfl,?_⟩
    rw [deficit,eq]
    unfold offset at high
    unfold floor
    omega
  obtain ⟨Y,k,le,arr⟩ := run.wait watch
  exact ⟨Y,k,by omega,arr⟩

end Mission
end Classification.General.PreTrack
