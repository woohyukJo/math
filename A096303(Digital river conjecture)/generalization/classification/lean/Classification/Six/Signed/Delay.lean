import Classification.Six.Signed.History

namespace Classification.Six.Signed

/-- Traverse the comparison only as far as the requested clock.
    The remaining growth budget keeps every visited input interior. -/
private theorem followDelay {k K e i x j t v : Nat} {y : Nat → Int} (hk : 259≤k)
    (g : Frame K e (5*6^k) (5*k+k/2) (11*6^k) y)
    (endAt : t≤5*6^k) (hit : 5*6^k≤v) (path : Six.Path 1 i x t v)
    (pos : At y (6*6^k) (5*6^k) i x) (lo : i≤j)
    (room : x+(j-i)*(5*k+6)<5*6^k) :
    ¬Outside y (6*6^k) (5*6^k) j := by
  induction path with
  | refl => omega
  | @step i x z t v eq rest ih =>
    by_cases now : j=i
    · subst j
      unfold At at pos
      unfold Outside
      omega
    have := rest.order
    have actual := interiorStep hk (by decide : (5=1 ∧ 6=2) ∨ (5=5 ∧ (6=6 ∨ 6=11)))
      (by omega) g (by omega : i<5*6^k) (by omega : x<5*6^k) pos
    have gain : R.s x≤5*(k+1) := R.lowDigits (k+1) _
      (by change x<6^(k+1);rw [Nat.pow_succ];omega)
    rw [show j-i=j-(i+1)+1 by omega,Nat.succ_mul] at room
    exact ih endAt hit (by unfold At;omega) (by omega) (by omega)

theorem delay {k K e i x j : Nat} {y : Nat → Int} (hk : 259≤k)
    (g : Frame K e (5*6^k) (5*k+k/2) (11*6^k) y)
    (early : i≤2) (check : i≤x) (low : x+3*6^(k-2)≤5*6^k)
    (pos : At y (6*6^k) (5*6^k) i x) (lo : i≤j) (hi : j<6^(k/4)) :
    ¬Outside y (6*6^k) (5*6^k) j := by
  have big : 36≤6^k := R.pow_mono (by omega : 2≤k)
  have align : 36 ∣ 5*6^k := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 6 (by omega : 2≤k)) _
  have tag := atTag hk (by unfold Window;decide : Window 5 6) (by omega) g (by omega) pos
  obtain ⟨t,v,endAt,hit,path⟩ := Six.exit (by unfold Mode;decide) tag align (by omega) (by omega)
  apply followDelay hk g endAt hit path pos lo
  have grow : 300*(k/4)+600<6^(k/4) := Reverse.growth R _ (by omega)
  have price := Nat.mul_le_mul (by omega : j-i≤6^(k/4)) (by omega : 5*k+6≤6^(k/4))
  rw [← Nat.pow_add] at price
  have : 6^(k/4+k/4)≤6^(k-2) := R.pow_mono (by omega : k/4+k/4≤k-2)
  have : 0<6^(k-2) := R.pow_pos _
  omega

end Classification.Six.Signed
