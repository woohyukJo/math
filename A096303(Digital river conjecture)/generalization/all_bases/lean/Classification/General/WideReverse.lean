import Classification.General.WideReversePeak
import Classification.General.PrefixWindow

/-!
DigitWitness §2 at the rational weight (b-1)/b. The deficit may be
decreased arbitrarily at each step. The three choices of a final
prefix need neither phase data nor numerical certificates.
-/
namespace Classification.General.WideReverse

variable {b K lo hi n h p : Nat} {A : Int} {f : Nat → Nat}

private theorem incompatible {C D U W x a : Nat}
    (positive : 0 < U) (gap : 8*D*a < 21*C)
    (price : C*U ≤ D*W) (low : 7*W ≤ 8*x) (top : 3*x ≤ a*U) : False := by
  apply Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right gap positive)
  calc
    _ = 21*(C*U) := Nat.mul_assoc _ _ _
    _ ≤ 21*(D*W) := Nat.mul_le_mul_left _ price
    _ = D*(3*(7*W)) := by rw [show 21=3*7 by decide]; ac_rfl
    _ ≤ D*(3*(8*x)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ low)
    _ = 8*D*(3*x) := by ac_rfl
    _ ≤ 8*D*(a*U) := Nat.mul_le_mul_left _ top
    _ = _ := (Nat.mul_assoc _ _ _).symm

theorem short_price (hb : 128 ≤ b) (short : h ≤ b) (n : Nat) :
    h*(b*(G b^n*T b^(1+0))) ≤ 2*(W b h*(b*G b^n)) := by
  rw [Nat.add_zero, Nat.pow_one]
  calc
    _ = h*T b*(b*G b^n) := by ac_rfl
    _ ≤ 2*W b h*(b*G b^n) :=
      Nat.mul_le_mul_right _ (before_lower (by omega) short)
    _ = _ := Nat.mul_assoc _ _ _

theorem long_price (hb : 128 ≤ b) (n : Nat) :
    7*b*(b*(G b^n*T b^(1+1))) ≤ 4*(W b 4*(b*G b^(n+1))) := by
  have mean : b*T b ≤ 2*G b := by
    have := OrderedCharge.heavy (by omega : 11 ≤ b)
    unfold G T
    omega
  have bound := Nat.mul_le_mul (four hb) mean
  calc
    _ = (7*T b*(b*T b))*(b*G b^n) := by rw [show 1+1=2 by decide,Nat.pow_two]; ac_rfl
    _ ≤ (2*W b 4*(2*G b))*(b*G b^n) := Nat.mul_le_mul_right _ bound
    _ = _ := by rw [Nat.pow_succ (G b) n,show 4=2*2 by decide]; ac_rfl

theorem scale_choice (hb : 128 ≤ b) (large : b^2 ≤ K) :
    ∃ n p : Nat, 2 ≤ n ∧ 1 ≤ p ∧ p < b ∧ p*b^n ≤ K ∧ K < (p+1)*b^n := by
  obtain ⟨n,depth,l,u⟩ := scaled_power_window (by omega : 2 ≤ b)
    (by decide : 0 < 1) (by rwa [Nat.one_mul] : 1*b^2 ≤ K)
  rw [Nat.one_mul] at l u
  rw [Nat.pow_succ'] at u
  have pos : 0 < b^n := Nat.pow_pos (by omega)
  exact ⟨n,K/b^n,depth,(Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.one_mul]),
    (Nat.div_lt_iff_lt_mul pos).mpr u,Nat.div_mul_le_self _ _,
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩

/-- A nonnegative reverse portion on at most K decreasing clocks
from K+b has terminal height strictly smaller than 16 b K. -/
theorem bound (hb : 128 ≤ b) (cost : -(↑(b/4 : Nat) : Int) ≤ A)
    (large : b^2 ≤ K) (init : f lo ≤ K+b) (span : lo ≤ hi) (time : hi-lo ≤ K)
    (steps : ∀ t, lo ≤ t → t < hi → (f (t+1):Int) ≤ Chart.positive b (-A) (hi-1-t) (f t)) :
    f hi < 16*b*K := by
  obtain ⟨n,p,depth,pos,le,low,top⟩ := scale_choice hb large
  have base : 2 ≤ b := by omega
  have input (j : Nat) := total (by omega : 11 ≤ b) cost init span time steps top le j
  have positive (j : Nat) : 0 < b*(G b^n*T b^(1+j)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos (gpos base)) (Nat.pow_pos (tpos base)))
  apply Nat.lt_of_not_ge
  intro high
  have enough : 16*p*b^n*b ≤ f hi := by
    calc
      _ = 16*b*(p*b^n) := by ac_rfl
      _ ≤ 16*b*K := Nat.mul_le_mul_left _ low
      _ ≤ _ := high
  by_cases small : 16*p ≤ b
  · exact incompatible (positive 0) (by omega) (short_price hb small n)
      (passed hb (by omega) small enough) (input 0)
  by_cases middle : 4*p < b
  · have cover : b*b^n*b ≤ f hi :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (by omega : b ≤ 16*p))) enough
    exact incompatible (positive 0) (by omega) (short_price hb (Nat.le_refl _) n)
      (passed hb (by omega) (Nat.le_refl _) cover) (input 0)
  have cover : 4*b^(n+1)*b ≤ f hi := by
    rw [Nat.pow_succ',← Nat.mul_assoc 4]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by omega : 4*b ≤ 16*p))) enough
  exact incompatible (positive 1) (by omega) (long_price hb n)
    (passed hb (by omega) (by omega) cover) (input 1)

end Classification.General.WideReverse
