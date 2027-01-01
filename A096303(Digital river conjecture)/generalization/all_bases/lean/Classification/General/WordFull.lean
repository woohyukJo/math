import Classification.General.WordBlocks

/-! A lower word with its exact terminal value, and a separate
truncation at the final cut. The latter avoids clipping the terminal
height at the beginning of the final cell. -/
namespace Classification.General.LowerWord
open ExitEval

variable {J : Job} {i j : Nat}

theorem tiled (mem : J ∈ roster) (test : check J = true) (start : i%J.groups=J.g)
    (low : 1 ≤ j) (high : j < J.b) :
    Chain J (J.b^5) 0 (j*J.b^3) (startAt J i)
      (point J (j*J.b^3) (J.offset (atIndex J i (j*J.b^3)))) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases first : j=0
    · subst j
      exact left mem test start
    exact (ih (by omega) (by omega)).append (interior mem test start (by omega) high)

theorem part (mem : J ∈ roster) (test : check J = true) (start : i%J.groups=J.g) :
    Chain J (J.b^5) 0 (J.b^4-J.b^3) (startAt J i) (atCut J i) := by
  have hb := base mem
  have le := Nat.pow_le_pow_right (by omega : 0 < J.b) (by decide : 3 ≤ 4)
  have h := tiled mem test start (by omega : 1 ≤ J.b-1) (by omega)
  have eq : (J.b-1)*J.b^3 = J.b^4-J.b^3 := by
    rw [Nat.sub_mul,width,Nat.one_mul]
  rw [eq] at h
  unfold atCut Job.deficit
  rw [show ((↑(J.b^3 : Nat) : Int)-1-J.offset (atIndex J i (J.b^4-J.b^3))) =
      ↑(J.b^4 : Nat)-1-↑(J.b^4-J.b^3 : Nat)-J.offset (atIndex J i (J.b^4-J.b^3)) by omega]
  exact h

theorem ready (mem : J ∈ roster) (test : check J = true) (start : i%J.groups=J.g) :
    Chain J (J.b^5) 0 (J.b^4) (startAt J i) (endAt J i) := by
  have hb := base mem
  have le := Nat.pow_le_pow_right (by omega : 0 < J.b) (by decide : 3 ≤ 4)
  let t := J.b^4-J.b^3
  let k := atIndex J i t
  have width : t+J.b^3=J.b^4 := Nat.sub_add_cancel le
  obtain ⟨pos,div,whole,_⟩ := spacing mem
  have tag : (k+J.b^3)%J.groups=J.g := by
    unfold k atIndex
    rw [← Nat.mod_add_mod,Nat.mod_mod_of_dvd _ div,Nat.mod_add_mod,
      show t+i+J.b^3=J.b^4+i by omega,← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd whole,
      Nat.zero_add,start]
  have valid := (Bool.and_eq_true_iff.mp (at_phase test (by
    exact Nat.mod_lt _ pos : k < J.ell))).2
  rw [if_pos tag] at valid
  have last := accepted mem (Nat.le_refl _) (Nat.le_of_eq width) valid
  rw [width,show index J k=atIndex J i (J.b^4) by
    unfold k; rw [index_move,width]] at last
  exact (part mem test start).append last

end Classification.General.LowerWord
