import Classification.General.WideReverseCharge

/-! A prefix of h complete cells of length b^n keeps at least seven
eighths of its unmodified mass. Charge the previously accumulated
loss and the possible new discounts at the leading digit separately. -/
namespace Classification.General.WideReverse
open Mass OrderedCharge

def G (b : Nat) := geom (weight b) b
def T (b : Nat) := b^(b-1)
def W (b h : Nat) := before (weight b) b h

variable {b n h : Nat}

theorem gpos (hb : 2 ≤ b) : 0 < G b := geom_pos (valid hb) (by omega)

theorem tpos (hb : 2 ≤ b) : 0 < T b := Nat.pow_pos (by omega)

theorem target (hb : 128 ≤ b) : 64*T b ≤ G b := by
  have fee := heavy (by omega : 11 ≤ b)
  have mul := Nat.mul_le_mul_right (b^(b-1)) hb
  unfold G T
  omega

theorem old_loss (hb : 128 ≤ b) (n : Nat) : 16*loss (weight b) b 4 n ≤ G b^n := by
  have base : 2 ≤ b := by omega
  have cap := heavy (by omega : 11 ≤ b)
  have room : T b < G b := by unfold T G; omega
  let num := lossNum (G b) (T b) 4 (rebate (weight b) b 1)
  let den := lossDen (G b) (T b)
  have pay : b^2*num < errorNum b 4*den :=
    loss_margin (by decide : 0 < 4) (by omega) (first_margin base) cap
  have price : 16*errorNum b 4 ≤ b^2 := by
    have := Nat.mul_le_mul_right b hb
    rw [errorNum,Nat.pow_two]
    omega
  have scaled : 16*num ≤ den := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2) (by omega : 0 < b))
    calc
      _ = 16*(b^2*num) := by ac_rfl
      _ ≤ 16*(errorNum b 4*den) := Nat.mul_le_mul_left _ (Nat.le_of_lt pay)
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ price
  have h : den * loss (weight b) b 4 n ≤ num*G b^n :=
    loss_bound base (valid base) (Nat.le_of_lt room) 4 n
  have hp : 0 < den := Nat.mul_pos (gpos base) (Nat.pow_pos (Nat.sub_pos_of_lt room))
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [Nat.mul_left_comm den 16]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h)
    (by rw [← Nat.mul_assoc 16]; exact Nat.mul_le_mul_right _ scaled)

theorem new_loss (hb : 128 ≤ b) (depth : 1 ≤ n) :
    16*((4+n-1)*rebate (weight b) b n) ≤ G b^n := by
  have cap := target hb
  have step (k : Nat) : 16*((k+4)*T b^(k+1)) ≤ G b^(k+1) := by
    induction k with
    | zero =>
      rw [Nat.zero_add,Nat.pow_one,Nat.pow_one,← Nat.mul_assoc]
      exact cap
    | succ k ih =>
      calc
        _ = 16*((k+1+4)*T b^(k+1))*T b := by rw [Nat.pow_succ (T b) (k+1)]; ac_rfl
        _ ≤ 16*((k+4)*64*T b^(k+1))*T b := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_right _ (by omega : k+1+4 ≤ (k+4)*64)))
        _ = 16*((k+4)*T b^(k+1))*(64*T b) := by ac_rfl
        _ ≤ _ := by rw [Nat.pow_succ (G b) (k+1)]; exact Nat.mul_le_mul ih cap
  have low : rebate (weight b) b n ≤ T b^n := Nat.sub_le _ _
  apply Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ low))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le depth
  rw [show 4+(1+k)-1=k+4 by omega,Nat.add_comm 1 k]
  exact step k

theorem missing_prefix (hb : 2 ≤ b) (short : h ≤ b) (n : Nat) :
    sumLevels (missing (weight b) b 4 (n+1)) (h*b^n) ≤
      W b h*(loss (weight b) b 4 n+(4+n-1)*rebate (weight b) b n) := by
  let z := weight b
  let extra := fun y => if y < 4+n-1 then rebate z b n else 0
  rw [W,sumLevels_blocks,← sumLevels_digit (valid hb) short,← sumLevels_mul_right]
  apply sumLevels_le
  intro a ha
  calc
    _ ≤ sumLevels (fun y => digit z b a*(missing z b 4 n y+extra y)) (b^n) :=
      sumLevels_le (fun _ hy => carry_bound hb (valid hb) (by omega) hy 4)
    _ ≤ _ := by
      rw [sumLevels_mul,sumLevels_plus]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_initial_le _ _ _) _)

theorem included (hb : 2 ≤ b) (short : h ≤ b) (n : Nat) :
    sumLevels (levelMass (weight b) b (n+1)) (h*b^n) = W b h*G b^n := by
  rw [levelMass_blocks hb (valid hb) short,levelMass_total hb (valid hb)]
  rfl

theorem retained (hb : 128 ≤ b) (depth : 1 ≤ n) (short : h ≤ b) :
    7*(W b h*G b^n) ≤ 8*sumLevels (rowWeight (weight b) b 4 (n+1)) (h*b^n) := by
  have base : 2 ≤ b := by omega
  have inside : h*b^n ≤ b^(n+1) := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ short
  have total : sumLevels (rowWeight (weight b) b 4 (n+1)) (h*b^n) +
      sumLevels (missing (weight b) b 4 (n+1)) (h*b^n) = W b h*G b^n := by
    rw [← sumLevels_plus,← included base short]
    apply sumLevels_congr
    intro i hi
    have ok := Nat.lt_of_lt_of_le hi inside
    rw [rowWeight,if_pos ok,missing,Nat.add_sub_of_le (adjusted_le base (valid base) ok 4)]
  have lossCap : 8*(loss (weight b) b 4 n+(4+n-1)*rebate (weight b) b n) ≤ G b^n := by
    have h1 := old_loss hb n
    have h2 := new_loss hb depth
    omega
  have bound := Nat.mul_le_mul_left 8 (missing_prefix base short n)
  rw [Nat.mul_left_comm 8 (W b h)] at bound
  have := Nat.le_trans bound (Nat.mul_le_mul_left _ lossCap)
  omega

end Classification.General.WideReverse
