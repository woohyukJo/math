import Classification.OctalPay
import Classification.OctalLaws

namespace Classification.Octal.Cost
variable {k s t i j d x y a l : Nat}

theorem priceStep (low : s≤7*k) (high : t≤7*k) (e : s+a=t+l) :
    price k s*25^l*22^a=price k t*25^a*22^l := by
  have id (b m u v : Nat) :
      price b m*25^u*22^v=T*(22^(m+v)*25^(7*b-m+u)) := by
    rw [price,Nat.pow_add,Nat.pow_add]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [id,id,e,show 7*k-s+l=7*k-t+a by omega]

theorem cheaper (le : s≤t) (high : t≤7*k) : price k t≤price k s := by
  have g := priceStep (s:=t) high (Nat.le_trans le high) (by omega : t+0=s+(t-s))
  simp only [Nat.pow_zero,Nat.mul_one] at g
  have l := Nat.mul_le_mul_left (price k s) (Nat.pow_le_pow_left (by decide : 22≤25) (t-s))
  rw [← g] at l
  exact Nat.le_of_mul_le_mul_right l (Nat.pow_pos (by decide))

theorem priceTop (k : Nat) : price k 0=T*D^k := by
  simp [price,D,Nat.pow_mul]

theorem priceBottom (k : Nat) : price k (7*k)=T*A^k := by
  simp [price,A,Nat.pow_mul]

theorem priceSplit (hj : j<8) (hs : s≤7*k) :
    price (k+1) (j+s)=R j*price k s := by
  rw [price,price,R,show 7*(k+1)-(j+s)=7-j+(7*k-s) by omega,
    Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

theorem atPrefix (hj : j<8) (hx : x<8^k) :
    price (k+1) (O.s (j*8^k+x))=R j*price k (O.s x) := by
  have g : O.s (j*8^k+x)=O.s j+O.s x := O.prefixSum j k _ hx
  rw [g,O.small _ hj,priceSplit hj (O.lowDigits k x hx)]

theorem reserveEq (hk : 3≤k) : Z k*484=Y k*625 := by
  unfold Z Y
  rw [show 7*k-2=7*k-4+2 by omega,Nat.pow_add,show 25^4=25^2*625 by decide,
      show 484=22^2 by decide]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem priceCarry (hk : 3≤k) (lo : 1≤j) (hi : j<8) :
    R j*Y k*22=price (k+1) (j-1+7*k)*25 := by
  rw [priceSplit (by omega : j-1<8) (Nat.le_refl _),priceBottom]
  have g : R j*25=R (j-1)*22 := by
    rw [R,R,show 7-(j-1)=7-j+1 by omega,Nat.pow_succ 25,
        show 22^j=22^(j-1)*22 by rw [← Nat.pow_succ,show (j-1).succ=j by omega]]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0<22)
  have h : Y k*22*22=T*A^k*25*25 := by
    unfold Y A
    rw [← Nat.pow_mul,show 7*k=7*k-2+2 by omega] -- normalize powers below
    rw [show 7*k-2+2-2=7*k-2 by omega,Nat.pow_add]
    simp only [Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [Nat.mul_assoc (R j),Nat.mul_assoc (R j),h]
  rw [← Nat.mul_assoc _ (T*A^k*25),Nat.mul_right_comm (R j) _ 25,g]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem crossingPrice (hk : 3≤k) (lo : 1≤j) (hi : j<8) (left : x<j*8^k) (hd : 1≤d) :
    Pays d (price (k+1) (O.s x)) (R j*Y k) := by
  have q : x/8^k<j := (Nat.div_lt_iff_lt_mul (O.pow_pos k)).mpr left
  have eq : O.s x=O.s (x/8^k)+O.s (x%8^k) := O.splitDigit x k
  rw [O.small (x/8^k) (by change _<8;omega)] at eq
  have : O.s (x%8^k)≤7*k := O.lowDigits _ _ (Nat.mod_lt _ (O.pow_pos k))
  have h : Pays 1 (price (k+1) (j-1+7*k)) (R j*Y k) := Nat.le_of_eq (priceCarry hk lo hi)
  exact (h.length hd).weaken (Nat.le_refl _) (cheaper (by omega) (by omega))

end Classification.Octal.Cost
