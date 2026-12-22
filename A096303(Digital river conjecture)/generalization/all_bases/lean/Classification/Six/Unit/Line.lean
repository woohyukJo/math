import Classification.Six.Blocks

namespace Classification.Six.Unit

/-- Translate each word by its own clock origin. The two digit
    contributions cancel, and the endpoint allowance is exactly the
    input allowance for the following word. -/
theorem line {a r i j x y H : Nat} (ha : a=1 ∨ a=2) (pos : 1≤r)
    (room : 5*(r+8)+2≤H)
    (rule : Bound a a 0 (6^r) H (2*6^r-1) (6^r+H))
    (time : j≤6^(r+8)) (low : x≤H)
    (tag : Tagged a a 0 i x) (path : Track a 0 i x j y) :
    y≤j+2*6^r := by
  let n := j/6^r
  have left : n*6^r≤j := Nat.div_mul_le_self _ _
  have right : j<(n+1)*6^r :=
    (Nat.div_lt_iff_lt_mul (show 0<6^r from R.pow_pos r)).mp (Nat.lt_succ_self _)
  have words (q : Nat) (hq : q≤n) :
      Block a a 0 (0+q*6^r) (6^r) (0+q*6^r) H (2*6^r-1) (6^r+H) := by
    rw [Nat.zero_add]
    apply translate pos _ _ rule
    · have d : R.s (q*6^r+0)=R.s q+R.s 0 := R.prefixSum _ r _ (R.pow_pos _)
      rw [Nat.add_zero,R.s_zero,Nat.add_zero] at d
      rw [d];omega
    intro z hz
    have := Nat.mul_le_mul_right (6^r) hq
    have : R.s z≤5*(r+8) := R.lowDigits (r+8) _ (by change z<6^(r+8);omega)
    omega
  have g := concat (r:=6^r) (Nat.le_refl _) words
  have bound := (g (Nat.zero_le i) (by omega) (by omega) tag path).1
  omega

end Classification.Six.Unit
