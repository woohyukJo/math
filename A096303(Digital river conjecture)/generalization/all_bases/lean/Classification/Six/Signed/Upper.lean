import Classification.Six.Signed.Phase
import Classification.Six.Signed.Initial

namespace Classification.Six.Signed

variable {H V K e t u k d : Nat} {x y : Int}

/-- Bound the positive excess over a spatial level T. A reset from
    below zero contributes at most K. -/
theorem upper {T : Nat} (cover : ∀ r<T, r+R.s r≤T+H) (low : K≤T+H)
    (rev : R.Rev (R.s T) H V false) (start : x≤((T+H:Nat):Int))
    (path : Path K e 0 t x u y) : y≤((T+V:Nat):Int) := by
  obtain ⟨f,b⟩ := rev (R.s T) (Int.le_refl _)
  have init : x≤((T+f t:Nat):Int) := by have := (b t).1;omega
  have lim := path.along (fun j z => z≤((T+f j:Nat):Int)) init (by
    intro j z _ _ bound
    have h := (b j).1
    rw [step];split
    · by_cases small : z.toNat<T
      · have := cover _ small;omega
      let w := z.toNat-T
      have s := R.subadd T w
      unfold w at s
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt small)] at s
      have g := (b j).2.2 w (by unfold w;omega) (by intro;contradiction)
      unfold ZeroCycle.Short.Radix.F at g
      rw [Nat.add_sub_cancel];unfold w at *;omega
    omega)
  have := (b u).2.1
  omega

theorem highPower (low : K≤6^k+5*k) (rev : R.Rev 1 (5*k) V false)
    (start : x<(K:Int)) (path : Path K e 0 t x u y) : y≤((6^k+V:Nat):Int) := by
  apply upper _ low (by rw [show R.s (6^k)=1 from R.powSum k];exact rev) (by omega) path
  intro r hr
  have : R.s r≤5*k := R.lowDigits k r hr
  omega

theorem highFive (low : K≤5*6^k+55) (rev : R.Rev 5 (5*k+60) V false)
    (start : x<(K:Int)) (path : Path K e 0 t x u y) : y≤((5*6^k+V:Nat):Int) := by
  have digit : R.s (5*6^k)=5 := by rw [Half.scaled,R.small 5 (by decide)]
  apply upper (T:=5*6^k) (H:=5*k+60) _ (by omega) (by rw [digit];exact rev) (by omega) path
  intro r hr
  have : R.s r≤5*(k+1) :=
    R.lowDigits (k+1) r (by change r<6^(k+1);rw [Nat.pow_succ'];omega)
  omega

end Classification.Six.Signed
