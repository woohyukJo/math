import Classification.General.RadixCrossUniform

/-! A unit-price offset m can pay for raising all positive knots by half of m. The initial jump uses convexity of the geometric sequence. -/
namespace Classification.General.Radix
namespace Crossing
open Mass

variable {z : Weight} {b d v n k x y s t j i p m W M U q R a h l : Nat}

theorem raise (hz : z.Valid) (old : Timing.Strict b z (signedRate z d 0) v 0)
    (le : h≤m) : Timing.Strict b z (signedRate z (d+h) m) v 0 := by
  rw [Timing.Strict,before_zero,Nat.mul_zero,Nat.add_zero] at old ⊢
  simp only [signedRate,Nat.pow_zero,Nat.mul_one] at old
  change z.q^(d+h)*z.n^m*before z b v < z.n^(d+h)*z.q^m*geom z b
  have discount : z.q^h*z.n^m≤z.n^h*z.q^m := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm (z.q^h)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hz.2) j)
  have pos := Nat.mul_pos (Nat.pow_pos hz.qpos (n:=h)) (Nat.pow_pos hz.1 (n:=m))
  rw [Nat.pow_add,Nat.pow_add]
  calc
    _ = z.q^d*before z b v*(z.q^h*z.n^m) := by ac_rfl
    _ < z.n^d*geom z b*(z.q^h*z.n^m) := Nat.mul_lt_mul_of_pos_right old pos
    _ ≤ z.n^d*geom z b*(z.n^h*z.q^m) := Nat.mul_le_mul_left _ discount
    _ = _ := by ac_rfl

theorem convex (hz : z.Valid) (fit : t+h≤b) (lo : h≤t) :
    2*scaled z b t≤scaled z b (t-h)+scaled z b (t+h) := by
  have le := Nat.pow_le_pow_left (Nat.le_of_lt hz.2) h
  have rect := Nat.mul_le_mul_right (z.n^h) le
  have up := Nat.mul_le_mul_left (z.q^h-z.n^h) le
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm (z.n^h) (z.q^h)] at up
  have cross : 2*(z.n^h*z.q^h)≤z.q^h*z.q^h+z.n^h*z.n^h := by
    have upper := Nat.mul_le_mul_left (z.q^h) le
    rw [Nat.mul_comm (z.n^h) (z.q^h)];omega
  have factor := Nat.mul_le_mul_left (z.n^(t-h)*z.q^(b-(t+h))) cross
  have h₁ : z.n^t=z.n^(t-h)*z.n^h := by rw [← Nat.pow_add,Nat.sub_add_cancel lo]
  have h₂ : z.q^(b-t)=z.q^(b-(t+h))*z.q^h := by rw [← Nat.pow_add];congr 1;omega
  have h₃ : z.q^(b-(t-h))=z.q^(b-t)*z.q^h := by rw [← Nat.pow_add];congr 1;omega
  unfold scaled
  rw [Nat.pow_add z.n t h,h₃,h₁,h₂]
  calc
    _ = z.n^(t-h)*z.q^(b-(t+h))*(2*(z.n^h*z.q^h)) := by ac_rfl
    _ ≤ _ := factor
    _ = _ := by rw [Nat.mul_add];ac_rfl

theorem first_bonus (pos : 0<s) (size : 80*s≤k) (large : 12*k≤b)
    (width : m≤80*s) :
    Timing.Strict b (Inner.heavy k) (signedRate (Inner.heavy k) (s*54+m/2-1) m)
      (s*54+m/2+1) 0 := by
  let z := Inner.heavy k
  have hz : z.Valid := Inner.heavy_valid (by omega)
  have le := block_many (v:=s*54) (t:=54) pos size (Nat.le_refl _) (by omega : s*54≤b)
  have low : 100000*k^b<199998*scaled z b (s*54) := by
    have test : 100000*80^54<199998*79^54 := by decide
    have gain := Nat.mul_lt_mul_of_pos_right test (Nat.pow_pos (n:=b) (by omega : 0<k))
    apply Nat.lt_of_mul_lt_mul_left (a:=80^54)
    rw [Nat.mul_left_comm _ 100000,Nat.mul_left_comm _ 199998]
    rw [Nat.mul_assoc,Nat.mul_assoc 199998] at gain
    exact Nat.lt_of_lt_of_le gain (Nat.mul_le_mul_left _ le)
  have mid := convex (b:=b) (t:=s*54) (h:=m/2+1) hz (by omega) (by omega)
  rw [show s*54+(m/2+1)=s*54+m/2+1 by omega] at mid
  have gap : 100000*z.q^b<100000*scaled z b (s*54+m/2+1)+99999*scaled z b (s*54-(m/2+1)) := by
    change 100000*z.q^b<199998*scaled z b (s*54) at low;omega
  have tail : 100000*z.n^b≤z.q^b := decay (by omega : 2≤k) large
  have old := strict_of_powers hz (by omega) (by omega) tail gap 0
  rw [show s*54+m/2-1=s*54-(m/2+1)+(m/2+m/2) by omega]
  exact raise hz old (by omega)
end Crossing

end Classification.General.Radix
