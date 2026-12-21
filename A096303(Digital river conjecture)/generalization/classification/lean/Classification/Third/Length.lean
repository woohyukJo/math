import Classification.OctalOne

namespace Classification.Octal.Third

/-- Choose a word length that fits strictly inside the available
    clock interval and still covers every permitted entry height. -/
theorem length {m : Nat} (hm : 19≤m) :
    ∃ p : Nat, 3≤p ∧ 7*(m+2)+4≤8^p ∧ 2*(7*(m+2)+4)*8^(2*p+10)<8^m ∧
      2*p+10<m ∧ p+4≤m ∧ (64≤m → p≤m-13) := by
  by_cases short : m≤60
  · refine ⟨3,by decide,by omega,?_,by omega,by omega,by omega⟩
    by_cases edge : m=19
    · subst m;decide
    have : 8^20≤8^m := O.pow_mono (by omega : 20≤m)
    omega
  let p := m/8
  have g : 300*p+600<8^p := Reverse.growth O p (by unfold p;omega)
  have room : 3≤p ∧ m≤8*p+7 ∧ p+(2*p+10)≤m ∧ p≤m-13 := by unfold p;omega
  refine ⟨p,by omega,by omega,?_,by omega,by omega,by omega⟩
  have b := Nat.mul_lt_mul_of_pos_right (show 2*(7*(m+2)+4)<8^p by omega)
    (show 0<8^(2*p+10) from O.pow_pos _)
  rw [← Nat.pow_add] at b
  exact Nat.lt_of_lt_of_le b (O.pow_mono room.2.2.1)

end Classification.Octal.Third
