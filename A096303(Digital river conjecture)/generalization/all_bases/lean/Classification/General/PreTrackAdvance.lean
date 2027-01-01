import Classification.General.PreTrackWait

/-! One short witness either triggers a wait on an earlier simple
cell or forces a close approach in its last cell. Each successful
wait advances the matched level by at least one cell. -/
namespace Classification.General.PreTrack

variable {b g a n m C d : Nat} {p : Int} {x : Nat → Int} {allow : Int → Prop}

def reserve (b : Nat) := b^(meshExtra b+25)+radius b (meshExtra b+25)+1

namespace Mission
variable (run : Mission b g a n m p x)
include run

theorem next (w : MatchedAt b m C d x) (far : C+b^(meshExtra b+24) < b^n)
    (word : PreMesh.Word b g ((2:Int)^C*p)) :
    ∃ Y k, C < Y ∧ Arrival b n m Y k x := by
  obtain ⟨l,lo,hi,f,pos,short,lt,last,time,entry,path,phase,under,hit⟩ := word
  have hb := run.price.hb
  have cap : l*b^(meshExtra b+23) ≤ b^(meshExtra b+24) := by
    rw [Nat.pow_succ' (n:=(meshExtra b+23))]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases early : ∃ t < hi, ↑((index b t+1)*b^(meshExtra b+24) : Nat) ≤ offset b C x t
  · obtain ⟨t,low,high⟩ := early
    have size : 0 < b^(meshExtra b+23) := Nat.pow_pos (by omega)
    have j : index b t < l := (Nat.div_lt_iff_lt_mul size).mpr (by omega)
    have endcell : t < (index b t+1)*b^(meshExtra b+23) :=
      (Nat.div_lt_iff_lt_mul size).mp (Nat.lt_succ_self _)
    have before : (index b t+1)*b^(meshExtra b+23) ≤ l*b^(meshExtra b+23) := Nat.mul_le_mul_right (b^(meshExtra b+23)) j
    exact run.approach (j:=index b t+1) w (by omega) (Nat.le_of_lt endcell)
      (by rw [Nat.add_sub_cancel]; exact Nat.div_mul_le_self _ _) (by omega) (by omega)
  have follow := run.follow w short (by omega : C+hi ≤ b^n) time
    (fun t h => Int.lt_of_not_ge (fun bad => early ⟨t,h,bad⟩))
  exact run.approach w pos time (Nat.le_of_lt last) (by omega)
    (follow.finish path phase under entry (Nat.le_of_lt lt) hit pos)

theorem close (arr : Arrival b n m C d x) (near : b^n ≤ C+b^(meshExtra b+24))
    (space : 5*reserve b ≤ b^(n+1)) :
    deficit b (b^n) x (b^n) ≤ 5*reserve b := by
  obtain ⟨stop,last,w⟩ := arr
  have hb := run.price.hb
  have bp : 0 < b := by omega
  have long := run.long
  have depth : d ≤ (meshExtra b+24) := by
    by_cases eq : C=b^n
    · have := last eq
      omega
    apply Nat.le_of_not_gt
    intro large
    have mult := Nat.dvd_sub (Nat.pow_dvd_pow b long)
      (Nat.dvd_trans (Nat.pow_dvd_pow b (by omega : (meshExtra b+25) ≤ d)) w.div)
    have := Nat.le_of_dvd (by omega : 0 < b^n-C) mult
    have : b^(meshExtra b+24) < b^(meshExtra b+25) := Nat.pow_lt_pow_succ (n:=(meshExtra b+24)) hb
    omega
  have err := w.near
  rw [offset,Nat.add_zero] at err
  have estimate : deficit b (b^n) x C ≤ reserve b := by
    have order := Nat.mul_le_mul_left (b-1) (by omega : d+1 ≤ (meshExtra b+25))
    have diff := Nat.mul_le_mul_left b near
    rw [Nat.mul_add,← Nat.pow_succ' (n:=(meshExtra b+24)),show (meshExtra b+24).succ=meshExtra b+25 by rfl] at diff
    unfold deficit reserve
    unfold radius floor at err ⊢
    omega
  by_cases attained : ↑(b*b^n:Nat) ≤ x (b^n)
  · unfold deficit
    omega
  have below (i : Nat) (_ : C ≤ i) (u : i ≤ b^n) : x i < ↑(b*b^n:Nat) := by
    by_cases eq : i=b^n
    · rw [eq]; omega
    rw [← Nat.pow_succ']
    exact run.miss i (by omega)
  have cut : b^2 ≤ reserve b := by
    have := Nat.pow_le_pow_right bp (by omega : 2 ≤ (meshExtra b+25))
    unfold reserve
    omega
  exact Nat.le_of_lt (run.held (Nat.dvd_refl _) (Nat.pow_pos bp) (Nat.le_refl _)
    (Nat.le_add_left _ _) stop below estimate (reverse run.price.base run.price.cost cut) space)

theorem success (words : PreMesh.Words b g allow) (ok : allow p)
    (rotate : Matched.Rotates (b^(meshExtra b+23)) allow)
    (space : 5*reserve b ≤ b^(n+1)) (arr : Arrival b n m C d x) :
    deficit b (b^n) x (b^n) ≤ 5*reserve b := by
  suffices loop : ∀ j, b^n ≤ C+j → deficit b (b^n) x (b^n) ≤ 5*reserve b from
    loop (b^n) (by omega)
  intro j
  induction j using Nat.strongRecOn generalizing C d with
  | ind j ih =>
    intro limit
    by_cases done : b^n ≤ C+b^(meshExtra b+24)
    · exact run.close arr done space
    have word := words _ (rotate _ arr.2.2.divides p ok)
    obtain ⟨Y,k,more,next⟩ := run.next arr.2.2 (by omega) word
    exact ih (j-1) (by omega) next (by omega)

end Mission
end Classification.General.PreTrack
