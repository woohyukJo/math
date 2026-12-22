import Quaternary.Descent
namespace Quaternary

theorem largeW (K : Nat) (hK : 749 ≤ K) : K+1 < W K := by
  have := linear (K/36) (by omega)
  have d : 4^(K/36+1) ≤ W K := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at d
  unfold W at *
  omega

theorem initialStep (K e i : Nat) (hK : 749 ≤ K) (he : e ≤ 1)
    (hi : U K - W K ≤ i) (hu : i < U K) (m : Nat) (hm : m < W K)
    (y : Int) (hl : -(K/2 : Nat) - (m : Int) - 1 ≤ y)
    (hy : y ≤ (K : Int) + m + 1) :
    -(K/2 : Nat) - (m : Int) ≤ update K e i y ∧ update K e i y ≤ (K : Int)+m := by
  have a := largeW K hK
  unfold U W at *
  have b := s_le_of_lt_pow (2*K/27) (4^(K/6)-1-i) (by omega)
  have c := s_compl (K/6) i hu
  have d := s_le_of_lt_pow (K/6+1) (i+e) (by rw [Nat.pow_succ]; omega)
  have f := s_le_of_lt_pow (2*K/27+1) y.toNat (by rw [Nat.pow_succ]; omega)
  have g := s_le_of_lt_pow (2*K/27+1) (-1-y).toNat (by rw [Nat.pow_succ]; omega)
  unfold update
  split <;> omega

/-- Use the first W(K) steps. Each update shrinks the two excesses
    by at least one, enough to enter the comparison region. -/
theorem initial (K e : Nat) (hK : 749 ≤ K) (he : e ≤ 1)
    (y : Int) (hy : Within K y) :
    let z := run K e (U K - W K) (W K) y;
    -((K/2 : Nat) : Int) ≤ z ∧ z ≤ K := by
  have hw : W K ≤ U K := Nat.pow_le_pow_right (by decide) (by omega)
  let a := U K - W K
  have aux (n : Nat) (hn : n ≤ W K) (z : Int)
      (hl : -((K/2 : Nat) : Int) - n ≤ z) (hu : z ≤ (K : Int) + n) :
      -((K/2 : Nat) : Int) ≤ run K e a n z ∧ run K e a n z ≤ K := by
    induction n generalizing z with
    | zero => rw [run]; omega
    | succ n ih =>
      have b := initialStep K e (a+n) hK he (by unfold a; omega) (by unfold a; omega)
        n hn z (by omega) (by omega)
      rw [run]
      exact ih (by omega) _ b.1 b.2
  unfold Within at hy
  exact aux (W K) (by omega) y (by omega) (by omega)

end Quaternary
