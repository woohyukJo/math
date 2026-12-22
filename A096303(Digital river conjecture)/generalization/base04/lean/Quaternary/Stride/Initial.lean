import Quaternary.Stride.Descent
import Quaternary.Initial
namespace Quaternary.Stride

theorem rhoPow (p i : Nat) (hi : i≤4^p) (hp : 1≤p) : rho i≤3*p := by
  by_cases t : 2*i<4^p
  · exact s_le_of_lt_pow p (2*i) t
  by_cases b : i=4^p
  · unfold rho
    rw [b,← Nat.add_zero (2*4^p),s_prefix 2 p 0 (Nat.pow_pos (by decide)),s_zero,small 2 (by decide)]
    omega
  have h := twice hp
  have r := splitRho hp (i:=i-L p) (by omega) 1
  rw [Nat.one_mul,Nat.add_sub_of_le (by omega),small 1 (by decide)] at r
  have := comp hp (i:=i-L p) (by omega)
  omega

theorem rhoComplement (p i : Nat) (hi : i<4^p) : rho i+rho (4^p-1-i)=3*p := by
  by_cases b : 2*i < 4^p
  · have c := block 1 p (2*i) b
    rw [show (1+1)*4^p-1-2*i=2*(4^p-1-i)+1 by omega,odd,small 1 (by decide)] at c
    unfold rho at *;omega
  have c := block 1 p (2*(4^p-1-i)+1) (by omega)
  rw [show (1+1)*4^p-1-(2*(4^p-1-i)+1)=2*i by omega,odd,small 1 (by decide)] at c
  unfold rho at *;omega
theorem initialStep (K e i : Nat) (hK : 749 ≤ K) (he : e ≤ 1)
    (hi : U K - W K ≤ i) (hu : i < U K) (m : Nat) (hm : m < W K)
    (y : Int) (hl : -(K/2 : Nat) - (m : Int) - 1 ≤ y)
    (hy : y ≤ (K : Int) + m + 1) :
    -(K/2 : Nat) - (m : Int) ≤ update K e i y ∧ update K e i y ≤ (K : Int)+m := by
  have a := largeW K hK
  unfold U W at *
  have b := rhoSmall (2*K/27) (4^(K/6)-1-i) (by omega)
  have c := rhoComplement (K/6) i hu
  have d := rhoPow (K/6) (i+e) (by omega) (by omega)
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

end Quaternary.Stride
