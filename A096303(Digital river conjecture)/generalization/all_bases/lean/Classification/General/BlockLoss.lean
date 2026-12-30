import Classification.General.BlockWeight
import Classification.General.OrderedMargin

/-! Exact finite form of BlockPotentials (4) at a full power. A line
    witness only requires a full power with its two endpoints trimmed.
    The reserve alternates with the parity of the next suffix length. -/
namespace Classification.General.Block
open Mass

/-- For L=G/T the loss fraction is T³/den G T. -/
def den (G T : Nat) := (G-T)*(G^2-T^2)

private def reserve (G T n : Nat) :=
  G * (n/2*(G^2-T^2) + if n%2 = 0 then T^2 else G*T)

variable {G T b n : Nat} {z : Weight}

private theorem balance {a c : Nat} (le : T ≤ G) (price : a*G = c*T) (i : Nat) :
    den G T * G * i + G*(i*(G^2-T^2)+c)*T = G*(i*(G^2-T^2)+a)*G := by
  let r := G^2-T^2
  unfold den
  calc
    _ = G * (i*r*((G-T)+T) + c*T) := by
      unfold r
      simp only [Nat.mul_add, Nat.add_mul]
      ac_rfl
    _ = _ := by
      rw [Nat.sub_add_cancel le, ← price, ← Nat.add_mul, Nat.mul_assoc]

private theorem reserve_step (le : T ≤ G) (n : Nat) :
    den G T * G * (n/2) + reserve G T (n+1)*T = reserve G T n*G := by
  unfold reserve
  by_cases even : n%2 = 0
  · rw [if_neg (by omega : (n+1)%2 ≠ 0), if_pos even,
        show (n+1)/2 = n/2 by omega]
    exact balance le (by rw [Nat.pow_two]; ac_rfl) _
  · rw [if_pos (by omega : (n+1)%2 = 0), if_neg even,
        show (n+1)/2 = n/2+1 by omega, Nat.succ_mul (n/2), Nat.add_assoc,
        Nat.sub_add_cancel (Nat.pow_le_pow_left le 2)]
    exact balance le (by rw [Nat.pow_two]; ac_rfl) _

private theorem advance {old new : Nat} (le : T ≤ G)
    (step : new ≤ G*(old+n/2*T^(n+1))) :
    den G T * new + reserve G T (n+1)*T^(n+2) ≤
      (den G T * old + reserve G T n*T^(n+1))*G := by
  apply Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ step) _)
  apply Nat.le_of_eq
  calc
    _ = den G T*old*G + (den G T*G*(n/2)+reserve G T (n+1)*T)*T^(n+1) := by
      rw [Nat.pow_succ T (n+1)]
      simp only [Nat.mul_add, Nat.add_mul]
      ac_rfl
    _ = _ := by rw [reserve_step le, Nat.add_mul (den _ _ * old)]; ac_rfl

private theorem with_reserve (hb : 2 ≤ b) (hz : z.Valid) (hG : G = geom z b)
    (hT : T = z.q^(b-1)) (le : T ≤ G) (n : Nat) :
    den G T * loss z b (n+1) + reserve G T n*T^(n+1) ≤ T^3*G^(n+1) := by
  induction n with
  | zero =>
    have l : loss z b 1 = 0 := by
      simpa [loss_zero] using loss_step hb hz 0
    rw [Nat.zero_add, l, Nat.mul_zero, Nat.zero_add]
    simp only [reserve, Nat.zero_div, Nat.zero_mul, Nat.zero_mod, if_true, Nat.zero_add,
      Nat.pow_one, show T^3 = T^2*T from Nat.pow_succ _ _]
    exact Nat.le_of_eq (by ac_rfl)
  | succ n ih =>
    have step : loss z b (n+2) ≤ G * (loss z b (n+1) + n/2*T^(n+1)) := by
      simpa only [hG, hT, Nat.add_sub_cancel] using loss_step hb hz (n+1)
    apply Nat.le_trans (advance le step)
    rw [Nat.pow_succ G (n+1), ← Nat.mul_assoc (T^3)]
    exact Nat.mul_le_mul_right _ ih

theorem loss_bound (hb : 2 ≤ b) (hz : z.Valid) (le : z.q^(b-1) ≤ geom z b) (n : Nat) :
    den (geom z b) (z.q^(b-1))*loss z b n ≤ (z.q^(b-1))^3 * (geom z b)^n := by
  cases n with
  | zero => simp [loss_zero]
  | succ n => exact Nat.le_trans (Nat.le_add_right _ _) (with_reserve hb hz rfl rfl le n)

theorem mass_bound (hb : 2 ≤ b) (hz : z.Valid) (le : z.q^(b-1) ≤ geom z b) (n : Nat) :
    let F := den (geom z b) (z.q^(b-1))
    (F-(z.q^(b-1))^3) * (geom z b)^n ≤ F * mass z b n := by
  have lossLe := loss_bound hb hz le n
  have all := congrArg (den (geom z b) (z.q^(b-1)) * ·) (partition hb hz n)
  simp only [Nat.mul_add] at all
  dsimp only
  rw [Nat.sub_mul]
  omega

end Classification.General.Block
