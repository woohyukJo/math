import Classification.General.RevBlockLoss

/-! The same two-step reserve as for complete spatial blocks gives
the exact rational loss factor on an arbitrary finite prefix. -/
namespace Classification.General.RevBlock
open Mass Block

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

private theorem budget_reserve (le : T ≤ G) (n : Nat) :
    den G T * budget G T (n+1) + reserve G T n*T^(n+1) ≤ T^3*G^(n+1) := by
  induction n with
  | zero =>
    simp only [budget,reserve,Nat.zero_div,Nat.zero_sub,Nat.zero_mul,Nat.mul_zero,
      Nat.zero_add,Nat.zero_mod,if_true,Nat.pow_one,show T^3 = T^2*T from Nat.pow_succ _ _]
    exact Nat.le_of_eq (by ac_rfl)
  | succ n ih =>
    have step : budget G T (n+2) ≤ G*(budget G T (n+1) + n/2*T^(n+1)) := by
      rw [budget,Nat.add_sub_cancel]
      exact Nat.le_refl _
    rw [Nat.pow_succ G (n+1),← Nat.mul_assoc (T^3)]
    exact Nat.le_trans (advance le step) (Nat.mul_le_mul_right _ ih)

theorem budget_bound (le : T ≤ G) (n : Nat) :
    den G T * budget G T n ≤ T^3*G^n := by
  cases n with
  | zero => simp [budget]
  | succ n => exact Nat.le_trans (Nat.le_add_right _ _) (budget_reserve le n)

theorem prefix_bound (hb : 2 ≤ b) (hz : z.Valid) (le : z.q^(b-1) ≤ geom z b)
    {x : Nat} (fit : x ≤ b^n) :
    let F := den (geom z b) (z.q^(b-1))
    (F-(z.q^(b-1))^3)*cumulative z b n x ≤ F*sumLevels (spatial z b n) x := by
  let F := den (geom z b) (z.q^(b-1))
  let G := geom z b
  let T := z.q^(b-1)
  let W := cumulative z b n x
  have loss : F*sumLevels (lost z b n) x ≤ T^3*W := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (geom_pos hz (by omega : 0 < b)) (n:=n))
    have limit := all_prefixes hb hz n x fit
    rw [levelMass_cumulative hb hz fit] at limit
    calc
      _ = F*(G^n*sumLevels (lost z b n) x) := by unfold G; ac_rfl
      _ ≤ F*(budget G T n*W) := Nat.mul_le_mul_left _ limit
      _ = F*budget G T n*W := (Nat.mul_assoc _ _ _).symm
      _ ≤ T^3*G^n*W := Nat.mul_le_mul_right _ (budget_bound le n)
      _ = _ := by unfold G; ac_rfl
  have sum : sumLevels (spatial z b n) x + sumLevels (lost z b n) x = W := by
    unfold W
    rw [← sumLevels_plus,← levelMass_cumulative hb hz fit]
    exact sumLevels_congr (fun _ lt => Nat.add_sub_of_le
      (spatial_le hb hz (Nat.lt_of_lt_of_le lt fit)))
  have eq := congrArg (F*·) sum
  dsimp only at eq
  rw [Nat.mul_add] at eq
  change (F-T^3)*W ≤ F*sumLevels (spatial z b n) x
  rw [Nat.sub_mul]
  omega

end Classification.General.RevBlock
