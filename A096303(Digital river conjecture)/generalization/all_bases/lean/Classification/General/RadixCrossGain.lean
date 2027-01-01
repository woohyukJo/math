import Classification.General.RadixCrossAllowance

/-! At all scales a delay of 56s with starting width two passes the integer harmonic test. The one-weight scalar test fails at the very same weight. -/
namespace Classification.General.Radix
namespace Crossing
open Mass

variable {z : Weight} {b d v n k x y s t j i p m W M U q R a h l : Nat}

theorem simple {gap : Int} (pos : 0<s) (large : 12*k≤b) (size : 80*s≤k)
    (width : m≤80*s) (cal : k*60^t≤163^t) (fit : k*t≤b)
    (pay : ↑(k*t:Nat)≤gap) (price : U+2≤58*s) (start : W≤m/2+2) :
    Allowance b m W U gap :=
  ⟨s,k,t,pos,size,large,width,cal,fit,pay,.inr (by omega)⟩

theorem double (pos : 0<s) : 2*(80*s-1)^(56*s)<(80*s)^(56*s) := by
  let k := 80*s
  have hp : 0<k := by unfold k;omega
  have scaled : 100*Inner.quad k (8*s)=221*(k*k) := by
    have eq : 10*(k+8*s)=11*k := by unfold k;omega
    have sq := congrArg (fun x => x*x) eq
    dsimp only at sq
    rw [Nat.mul_mul_mul_comm 10,Nat.mul_mul_mul_comm 11] at sq
    unfold Inner.quad;omega
  have rise := Nat.mul_le_mul_left 100 (Inner.second_order hp (8*s))
  rw [← Nat.mul_assoc,scaled,← Nat.mul_assoc 100,← Nat.mul_assoc 100] at rise
  have seed : 221*(k-1)^(8*s)≤200*k^(8*s) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hp)
    calc
      _ = 221*(k*k)*(k-1)^(8*s) := by ac_rfl
      _ ≤ _ := rise
      _ = _ := by rw [show (200:Nat)=100*2 by decide];ac_rfl
  have full := Nat.pow_le_pow_left seed 7
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,show 8*s*7=56*s by omega] at full
  have gain := Nat.mul_lt_mul_of_pos_right (by decide : 200^7*2<221^7)
    (Nat.pow_pos (by unfold k;omega : 0<k-1) (n:=56*s))
  apply Nat.lt_of_mul_lt_mul_left (a:=200^7)
  rw [← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le gain full

theorem insufficient (hz : z.Valid) (le : v≤b) (drop : 2*z.n^v<z.q^v) :
    ¬Timing.Pays b z v 0 := by
  intro pass
  have left := before_telescope hz le
  have total := before_telescope hz (Nat.le_refl b)
  rw [before_all] at total
  have step := Nat.mul_lt_mul_of_pos_right drop (Nat.pow_pos hz.qpos (n:=b-v))
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le le] at step
  have small : 2*scaled z b v<z.q^b := step
  have less : geom z b<2*before z b v := by
    apply Nat.lt_of_mul_lt_mul_right (a:=z.q-z.n)
    rw [Nat.mul_assoc];omega
  rw [Timing.Pays,Nat.sub_zero] at pass
  have paid := Nat.mul_le_mul_left (z.n^v) (Nat.le_of_lt less)
  rw [Nat.mul_left_comm,← Nat.mul_assoc] at paid
  have bigger := Nat.mul_le_mul_right (before z b v) (Nat.le_of_lt drop)
  have := Nat.mul_le_mul_left (z.n^v) (Nat.sub_le (geom z b) (before z b (0+2)))
  omega

theorem improvement (pos : 0<s) (large : 960*s≤b) (pay : 80*s*(80*s-1)^p≤(80*s)^p) :
    Certificate b 2 (56*s) (56*s) 0 p ∧ ¬Timing.Pays b (Inner.heavy (80*s)) (56*s) 0 :=
  ⟨uniform_certificate pos (Nat.le_refl (80*s)) (by omega) (by omega) pay (by omega),
   insufficient (Inner.heavy_valid (by omega)) (by omega) (double pos)⟩
end Crossing

end Classification.General.Radix
