import Classification.General.WideReverseCharge

/-!
The row potential stops increasing after the last row on its grid.
Consequently neither the exact rule nor a bound on intermediate
heights is required. Each clock pays at most 4/3 of its digit weight
after division by the row width.
-/
namespace Classification.General.WideReverse
open Mass OrderedCharge

variable {z : Weight} {s t a m X Y : Nat} {e : Int}

private theorem pay_clock (hz : z.Valid) (price : Quote z X (Y*scaled z m s) e)
    (hs : s ≤ m) (ht : t ≤ m) (enough : (t : Int) ≤ s+e+a) :
    z.n^a * X ≤ z.q^a * Y * scaled z m t := by
  let i := (-e).toNat
  let j := e.toNat
  have lifted : Compare z X (Y*z.q^m) i (j+s) := by
    unfold Compare
    rw [Nat.pow_add, Nat.pow_add]
    calc
      _ = X*z.n^i*z.q^j*z.q^s := by ac_rfl
      _ ≤ Y*scaled z m s*z.q^i*z.n^j*z.q^s := Nat.mul_le_mul_right _ price
      _ = Y*(scaled z m s*z.q^s)*z.q^i*z.n^j := by ac_rfl
      _ = _ := by rw [scaled_exact hs]; ac_rfl
  have cmp := Compare.move hz lifted (by unfold i j; omega : i+t ≤ a+(j+s))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hz.qpos (n := t))
  calc
    _ = X*z.n^a*z.q^t := by ac_rfl
    _ ≤ Y*z.q^m*z.q^a*z.n^t := cmp
    _ = z.q^a*Y*(z.n^t*z.q^m) := by ac_rfl
    _ = _ := by rw [← scaled_exact ht]; ac_rfl

variable {b n x y lo hi u : Nat} {A : Int} {f : Nat → Nat}

theorem saturated (hb : 2 ≤ b) (past : b^n ≤ x/b) (y : Nat) :
    V b n y ≤ V b n x := by
  by_cases low : y ≤ x
  · exact integral_mono _ _ _ _ _ low
  let z := weight b
  let row := fun t => rowWeight z b 4 n (t/b)
  have rest : sumLevels (fun j => row (x+j)) (y-x) = 0 := by
    rw [← Nat.mul_zero (y-x),← sumLevels_const]
    apply sumLevels_congr
    intro j _
    have high : b^n ≤ (x+j)/b := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < b)] at past ⊢
      omega
    exact if_neg (Nat.not_lt.mpr high)
  have all := sumLevels_split row x (y-x)
  rw [Nat.add_sub_of_le (by omega : x ≤ y), rest, Nat.add_zero] at all
  exact Nat.le_of_eq all

theorem charge (hb : 11 ≤ b) (cost : -(↑(b/4 : Nat) : Int) ≤ A)
    (inside : u < b^n) (move : (y:Int) ≤ Chart.positive b (-A) u x) :
    3*V b n y ≤ 3*V b n x + 4*b*levelMass (weight b) b n u := by
  have base : 2 ≤ b := by omega
  by_cases far : b^n ≤ x/b
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (saturated base far y)) (Nat.le_add_right _ _)
  have price := gain (Y:=y) hb (Nat.lt_of_not_ge far)
  have bits := digits_eq base x
  unfold Chart.positive at move
  have ok : (digits b u:Int) ≤ ↑(digits b (x/b)) +
      (↑(x%b : Nat)-((y:Int)-x))+↑(b/4 : Nat) := by omega
  have raw : (b-1)^(b/4)*(V b n y-V b n x) ≤
      b^(b/4)*b*levelMass (weight b) b n u :=
    pay_clock (valid base) price (digits_power_bound base (Nat.lt_of_not_ge far))
      (digits_power_bound base inside) ok
  have pos : 0 < (b-1)^(b/4) := Nat.pow_pos (by omega)
  have total : 3*(V b n y-V b n x) ≤ 4*b*levelMass (weight b) b n u := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = 3*((b-1)^(b/4)*(V b n y-V b n x)) := by ac_rfl
      _ ≤ 3*(b^(b/4)*b*levelMass (weight b) b n u) := Nat.mul_le_mul_left _ raw
      _ = 3*b^(b/4)*(b*levelMass (weight b) b n u) := by ac_rfl
      _ ≤ 4*(b-1)^(b/4)*(b*levelMass (weight b) b n u) :=
        Nat.mul_le_mul_right _ (lift_cost base)
      _ = _ := by ac_rfl
  rw [Nat.mul_sub] at total
  omega

theorem path (hb : 11 ≤ b) (cost : -(↑(b/4 : Nat) : Int) ≤ A)
    (span : lo ≤ hi) (clock : hi-lo ≤ b^n)
    (steps : ∀ t, lo ≤ t → t < hi → (f (t+1):Int) ≤ Chart.positive b (-A) (hi-1-t) (f t)) :
    3*V b n (f hi) ≤ 3*V b n (f lo)+4*b*sumLevels (levelMass (weight b) b n) (hi-lo) := by
  suffices walk : ∀ m t, t+m = hi → lo ≤ t →
      3*V b n (f hi) ≤ 3*V b n (f t)+4*b*sumLevels (levelMass (weight b) b n) m
    from walk (hi-lo) lo (Nat.add_sub_of_le span) (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro t eq _
    rw [show t=hi by omega]
    exact Nat.le_add_right _ _
  | succ m ih =>
    intro t eq start
    have step := charge hb cost (by omega : hi-1-t < b^n) (steps t start (by omega))
    rw [show hi-1-t=m by omega] at step
    have rest := ih (t+1) (by omega) (by omega)
    rw [sumLevels,Nat.mul_add]
    omega

end Classification.General.WideReverse
