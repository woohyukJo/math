import Classification.General.OrderedCarry

/-!
The finite carry sum of OrderedCharge §2. Write G for the one-digit
numerator, T for its denominator and d=G−T. The reserve at depth n
pays for all later carries. This avoids passage to an infinite series.
-/

namespace Classification.General.OrderedCharge
open Mass

def lossNum (G T A C : Nat) := A*C*(G-T)^2 + ((A+1)*(G-T)+T)*T^2
def lossDen (G T : Nat) := G*(G-T)^2

variable {G T A C n b : Nat} {z : Weight}

private theorem reserve_split (le : T ≤ G) (i : Nat) :
    (G-T)^2*i + ((i+1)*(G-T)+T)*T = (i*(G-T)+T)*G := by
  generalize hd : G-T = d
  have h : G = d+T := by omega
  rw [h, Nat.pow_two, Nat.succ_mul]
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

private theorem advance (le : T ≤ G) {W U i : Nat}
    (step : W ≤ G*(U+i*T^n)) :
    lossDen G T * W + G^2 * ((i+1)*(G-T)+T) * T^(n+1) ≤
      (lossDen G T * U + G^2 * (i*(G-T)+T) * T^n) * G := by
  apply Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (lossDen G T) step) _)
  apply Nat.le_of_eq
  calc
    _ = lossDen G T * U * G +
        G^2 * ((G-T)^2*i + ((i+1)*(G-T)+T)*T) * T^n := by
      unfold lossDen
      rw [Nat.pow_succ T n, Nat.pow_two G]
      simp only [Nat.mul_add, Nat.add_mul]
      ac_rfl
    _ = _ := by rw [reserve_split le, Nat.add_mul (lossDen _ _ * U)]; ac_rfl

private theorem geometric_loss (hb : 2 ≤ b) (hz : z.Valid)
    (hg : G = geom z b) (ht : T = z.q^(b-1)) (le : T ≤ G) (A : Nat) (hn : 2 ≤ n) :
    lossDen G T * loss z b A n + G^2 * ((A+n-1)*(G-T)+T) * T^n ≤
      lossNum G T A (rebate z b 1) * G^n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
    have first := loss_two hb hz A
    rw [← hg] at first
    apply Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (lossDen G T) first) _)
    apply Nat.le_of_eq
    rw [Nat.add_zero, show A+2-1 = A+1 by omega, lossNum, Nat.add_mul (A * _ * _),
      lossDen, Nat.pow_two G]
    ac_rfl
  | succ k ih =>
    let n := 2+k
    have small : rebate z b n ≤ T^n := by
      rw [ht]
      exact Nat.sub_le _ _
    have step : loss z b A (n+1) ≤ G * (loss z b A n + (A+n-1)*T^n) := by
      rw [hg]
      exact Nat.le_trans (carry_step hb hz A n)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _))
    change lossDen G T * loss z b A (n+1) + G^2 * ((A+(n+1)-1)*(G-T)+T)*T^(n+1) ≤
      lossNum G T A (rebate z b 1)*G^(n+1)
    rw [show A+(n+1)-1 = (A+n-1)+1 by unfold n; omega, Nat.pow_succ G n,
      ← Nat.mul_assoc (lossNum _ _ _ _)]
    exact Nat.le_trans (advance le step) (Nat.mul_le_mul_right _ ih)

theorem loss_bound (hb : 2 ≤ b) (hz : z.Valid) (le : z.q^(b-1) ≤ geom z b)
    (A n : Nat) :
    lossDen (geom z b) (z.q^(b-1)) * loss z b A n ≤
      lossNum (geom z b) (z.q^(b-1)) A (rebate z b 1) * (geom z b)^n := by
  cases n with
  | zero => simp [loss_zero]
  | succ n =>
    cases n with
    | zero => simp [loss_one hb hz]
    | succ n =>
      exact Nat.le_trans (Nat.le_add_right _ _)
        (geometric_loss hb hz rfl rfl le A (by omega))

end Classification.General.OrderedCharge
