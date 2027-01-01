import Classification.General.PreNetChildren

/-! At every admissible pair of scales, the contaminated children occupy a controlled fraction of the parent. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y w u t l : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

namespace Model
variable (P : Model b n)

def unit (b n : Nat) := b^(n+2+1)
def need (b n k w : Nat) :=
  4*(8*(k*w))*(2*(2*(coeff b n*w))+2)*(unit b n*unit b n+2)+1
structure Scale (b n k s w : Nat) : Prop where
  pos : 1≤w
  half : 2*w≤s
  cost : 4*(k*w)*(coeff b n*s) ≤ b^w
  edge : 8*(k*w)*(n+1)*4 ≤ b^w
  deep : (n+2+1)*(need b n k w*need b n k w) ≤ s

theorem square (b w : Nat) : b^(2*w)=b^w*b^w := by
  rw [Nat.two_mul,Nat.pow_add]

theorem rare (hb : 2≤b) (scale : Scale b n k s w) (x : Nat) :
    4*(k*w)*count (P.bad x s w) (b^s) ≤ b^s := by
  have dv := Nat.pow_dvd_pow b scale.half
  have g := count_many (n:=n+1) (fun i v => danger (b^(2*w)) (b^w) (P.V i x+v))
    (fun i _ => count_guard (Nat.pow_pos (by omega : 0<b)) dv _ _)
  have a : 8*(k*w)*count (P.guard x w) (b^s) ≤ b^s := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ g)
    calc
      _ = b^s/b^(2*w)*((8*(k*w)*(n+1)*4)*b^w) := by ac_rfl
      _ ≤ b^s/b^(2*w)*(b^w*b^w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ scale.edge)
      _ = b^s := by rw [← square,Nat.div_mul_cancel dv]
  have cap : (unit b n)^(need b n k w*need b n k w) ∣ b^s := by
    rw [unit,← Nat.pow_mul];exact Nat.pow_dvd_pow b scale.deep
  have z := fall.count_le (spread hb (Nat.le_refl (n+2)) (unit b n) rfl cap
    (P.bank x) (P.focus x s w) (k:=8*(k*w)) (M:=2*(coeff b n*w))
    (Nat.lt_succ_self _))
  have both := Nat.mul_le_mul_left (4*(k*w)) (count_union (P.guard x w)
    (fun t => (score b n (P.bank x) t-P.focus x s w).natAbs ≤ 2*(coeff b n*w)) (b^s))
  unfold bad
  rw [Nat.mul_assoc 4]
  rw [Nat.mul_add, Nat.mul_assoc 4, Nat.mul_assoc 4, Nat.mul_assoc 4] at both
  rw [Nat.mul_assoc 8] at a z
  omega
end Model

end Classification.General.PreNearby.Spread
