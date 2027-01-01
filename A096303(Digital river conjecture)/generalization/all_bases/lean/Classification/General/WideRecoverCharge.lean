import Classification.General.WideRecoverSize

/-! A discrete replacement for the logarithmic bound in DigitWitness.
The integer q = k/20 is large enough to hold any deficit below 16bK.
Hence the tail consumes at least four fifths of K per clock. -/
namespace Classification.General.WideRecover

variable {b k Y t j w : Nat} {A : Int} {x : Nat → Int}

/-- Avoid logarithms by writing q = ⌊k/20⌋. Then q ≥ 6 and
k ≤ b^(q−3), while 16b(b−1) ≤ b³. -/
theorem capacity (hb : 128 ≤ b) (hk : b+4 ≤ k) :
    16*b*((b-1)*k) ≤ b^(k/20) := by
  let q := k/20
  have large : 6 ≤ q := by unfold q; omega
  have fit : k ≤ b^(q-3) := by
    have growth := pow_grows (by omega : 2 ≤ b) (q-4)
    have extra := Nat.mul_le_mul_right (b^(q-4)) hb
    rw [← Nat.pow_succ',show (q-4).succ=q-3 by omega] at extra
    unfold q at *
    omega
  calc
    _ ≤ b*b*(b*b^(q-3)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul (by omega) fit)
    _ = b^(k/20) := by
      rw [← Nat.mul_assoc,← Nat.pow_two,← Nat.pow_succ,← Nat.pow_add,
        show (Nat.succ 2)+(q-3)=k/20 by unfold q; omega]

theorem digit_charge (hb : 128 ≤ b) (hk : b+4 ≤ k) (bound : w < 16*b*((b-1)*k)) :
    20*digits b w ≤ (b-1)*k := by
  have charge := digits_power_bound (by omega : 2 ≤ b)
    (Nat.lt_of_lt_of_le bound (capacity hb hk))
  have le := Nat.mul_le_mul_left (b-1) (by omega : 20*(k/20) ≤ k)
  rw [Nat.mul_left_comm] at le
  omega

/-- Strict progress in the deficit, with the denominator 5 cleared. -/
theorem pay (hb : 128 ≤ b) (hk : b+4 ≤ k) (cost : -(↑(b/4 : Nat):Int) ≤ A)
    (bound : w < 16*b*((b-1)*k)) (short : j < 20*b) :
    5*((w:Int)+digits b w+1-↑((b-1)*k : Nat)-A+digits b j)+4*↑((b-1)*k : Nat)
      < 5*(w:Int) := by
  have wide : 20*b ≤ b^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have extra := digits_power_bound (by omega : 2 ≤ b) (Nat.lt_of_lt_of_le short wide)
  have charge := digit_charge hb hk bound
  have room := Nat.mul_le_mul_left (b-1) (by omega : 132 ≤ k)
  omega

/-- If every output through 20b were still a deficit then the upper
bound would already be negative. Only the first 20b inputs are used. -/
theorem consumed {v : Nat → Int} (hb : 128 ≤ b) (hk : b+4 ≤ k)
    (cost : -(↑(b/4 : Nat):Int) ≤ A) (live : ∀ j ≤ 20*b, 0 ≤ v j)
    (small : (v 0).toNat < 16*b*((b-1)*k))
    (step : ∀ j < 20*b, v (j+1) ≤ v j + digits b (v j).toNat + 1 -
      ↑((b-1)*k : Nat) - A + digits b j) : False := by
  let K := (b-1)*k
  have bound (i : Nat) (hi : i ≤ 20*b) :
      5*(v i).toNat+i*(4*K) < 5*(16*b*K) := by
    induction i with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      exact Nat.mul_lt_mul_of_pos_left small (by decide)
    | succ i ih =>
      have prev := ih (by omega)
      have charge := pay hb hk cost (by omega : (v i).toNat < 16*b*K) hi
      have old := live i (by omega)
      have now := live (i+1) hi
      have update := step _ hi
      rw [Nat.succ_mul i]
      unfold K at *
      omega
  have last := bound (20*b) (Nat.le_refl _)
  rw [show (20*b)*(4*K)=5*(16*b*K) by
    rw [show (20:Nat)=5*4 by decide,show (16:Nat)=4*4 by decide]; ac_rfl] at last
  omega

end Classification.General.WideRecover
