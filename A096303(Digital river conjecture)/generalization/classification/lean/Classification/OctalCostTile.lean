import Classification.OctalLoss
namespace Classification.Octal.Cost

/-- At a new digit all copies except the first lose the same
    (unscaled) initial part of the potential. -/
def trim (a k j : Nat) := if j=0 then 0 else E a k

def total (a k : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => total a k f j+R j*(f (8^k-1)-trim a k j)

def extend (a k : Nat) (f : Nat → Nat) (x : Nat) :=
  let j := x/8^k
  total a k f j+R j*(f (x%8^k)-trim a k j)

variable {k a t j x y l : Nat} {f : Nat → Nat}

theorem inside (a k j : Nat) (f : Nat → Nat) (ht : t<8^k) :
    extend a k f (j*8^k+t)=total a k f j+R j*(f t-trim a k j) := by
  have pos : 0<8^k := O.pow_pos k
  unfold extend
  rw [Nat.mul_comm j,Nat.mul_add_div pos,Nat.mul_add_mod,Nat.div_eq_of_lt ht,
    Nat.mod_eq_of_lt ht,Nat.add_zero]

theorem copyZero (a k : Nat) (f : Nat → Nat) (ht : t<8^k) :
    extend a k f t=D*f t := by
  have r : R 0=D := by decide
  simpa only [Nat.zero_mul,Nat.zero_add,total,r,trim,if_true,Nat.sub_zero] using
    inside a k 0 f ht

theorem copyEnd (a k j : Nat) (f : Nat → Nat) (hj : 0<j) :
    extend a k f (j*8^k-1)=total a k f j := by
  cases j with
  | zero => omega
  | succ j =>
    have pos : 0<8^k := O.pow_pos k
    rw [Nat.succ_mul,show j*8^k+8^k-1=j*8^k+(8^k-1) by omega,inside _ _ _ _ (by omega),total]

theorem pieces (k y : Nat) (hy : y<8^(k+1)) :
    ∃ j t, j<8 ∧ t<8^k ∧ y=j*8^k+t := by
  have pos : 0<8^k := O.pow_pos k
  refine ⟨y/8^k,y%8^k,(Nat.div_lt_iff_lt_mul pos).mpr ?_,Nat.mod_lt _ pos,?_⟩
  · rw [Nat.mul_comm,← Nat.pow_succ];exact hy
  rw [Nat.mul_comm,Nat.div_add_mod]

theorem keepSeed (hk : 3≤k) (p : Preserves a k f) :
    Preserves a (k+1) (extend a k f) := by
  intro x hx
  have h : 512≤8^k := O.pow_mono hk
  rw [copyZero _ _ _ (by omega),p x hx,Nat.pow_succ',Nat.mul_assoc]

theorem increasing (v : Valid a k f) (le : x≤y) (lim : y<8^(k+1)) :
    extend a k f x≤extend a k f y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    obtain ⟨j,t,_,ht,rfl⟩ := pieces k y lim
    rw [inside _ _ _ _ ht]
    by_cases localStart : j*8^k≤x
    · let r := x-j*8^k
      have hr : r≤t := by unfold r;omega
      rw [show x=j*8^k+r by unfold r;omega,inside _ _ _ _ (Nat.lt_of_le_of_lt hr ht)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (v.mono hr ht) _)) _
    have pos : 0<j := by
      by_cases h : j=0
      · rw [h,Nat.zero_mul] at localStart;omega
      omega
    have e := ih (j*8^k-1) (by omega) (by omega) (by omega)
    rw [copyEnd _ _ _ _ pos] at e
    exact Nat.le_trans e (Nat.le_add_right _ _)

theorem samePiece (v : Valid a k f) (hj : j<8) (hx : x<t) (ht : t<8^k)
    (le : t≤x+l) (ok : jump a l=true) :
    Pays l (price (k+1) (O.s (j*8^k+x)))
      (extend a k f (j*8^k+t)-extend a k f (j*8^k+x)) := by
  have small : x<8^k := by omega
  rw [atPrefix hj small,inside _ _ _ _ ht,inside _ _ _ _ small,
    Nat.add_sub_add_left,← Nat.mul_sub]
  exact ((v.step hx ht le ok).scale (R j)).weaken (Nat.mul_le_mul_left _ (by omega))
    (Nat.le_refl _)

end Classification.Octal.Cost
