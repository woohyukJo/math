import Classification.OctalCostSeed
namespace Classification.Octal.Cost
variable {a k n t : Nat} {f : Nat → Nat}

/-- The leftmost 512 entries are copied without any loss. -/
def Preserves (a k : Nat) (f : Nat → Nat) :=
  ∀ x<512, f x=D^k*seed a x

def E (a k : Nat) := D^k*loss a k

theorem tailLinear (hn : 64≤n) : Pays n 1 (16*n+2) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases lo : 64≤n
    · have g := ih lo
      unfold Pays at g ⊢
      rw [Nat.pow_succ,Nat.pow_succ,Nat.one_mul]
      rw [Nat.one_mul] at g
      have more := Nat.mul_le_mul_right (22^n) (show (16*(n+1)+2)*22≤25*(16*n+2) by omega)
      rw [Nat.mul_assoc 25] at more
      rw [Nat.mul_comm (22^n),← Nat.mul_assoc,Nat.mul_comm (25^n)]
      exact Nat.le_trans more (Nat.mul_le_mul_left _ g)
    rw [show n=63 by omega]
    unfold Pays;decide +kernel

theorem coverDigits (k : Nat) : Pays (7*k) (T*A^k) (T*D^k) := by
  unfold Pays A D
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_right_comm];exact Nat.le_refl _

theorem capZ (hk : 3≤k) : Z k≤T*D^k := by
  unfold Z D
  rw [← Nat.pow_mul]
  have g := Nat.pow_le_pow_left (by decide : 22≤25) (7*k-4)
  have h := Nat.mul_le_mul_right (25^4) (Nat.mul_le_mul_left T g)
  rw [Nat.mul_assoc T (25^_),← Nat.pow_add, Nat.sub_add_cancel (by omega : 4≤7*k)] at h
  exact h

theorem floorY (hk : 3≤k) : T*A^k≤Y k := by
  unfold Y A
  have g := Nat.mul_le_mul_left (T*22^(7*k-2)) (by decide : 22^2≤25^2)
  rw [Nat.mul_assoc T _ (22^2),← Nat.pow_add,Nat.sub_add_cancel (by omega : 2≤7*k)] at g
  rw [← Nat.pow_mul]
  exact g

theorem bigLoss (hk : 3≤k) (v : Valid a k f)
    (ht : t<8^k) (wide : 7*k+64≤t) (size : t≤8*(t-7*k)) :
    Pays t (Y k) (f t-E a k+Z k) := by
  have t0 := (tailLinear (by omega : 64≤t-7*k)).scale (T*D^k)
  rw [Nat.mul_one] at t0
  have h := (coverDigits k).chain t0
  rw [Nat.add_sub_of_le (by omega : 7*k≤t)] at h
  apply h.weaken _ (floorY hk)
  have g := v.linear ht
  have z := capZ hk
  have m := Nat.mul_le_mul_left (T*D^k) (by omega : 2*t+1≤16*(t-7*k)+2)
  rw [Nat.mul_succ] at m
  omega

theorem numericLoss (ha : a=1 ∨ a=2) (hk : 3≤k) (small : k≤7)
    (keep : Preserves a k f) (ht : t<128) (active : E a k<f t) :
    Pays t (Y k) (f t-E a k+Z k) := by
  have g := baseChecks.2.2.2.2.2.2
  rw [List.all_eq_true] at g
  have both := g (k-3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hk,Bool.and_eq_true] at both
  have test : checkLoss a k=true := by rcases ha with rfl|rfl;exact both.1;exact both.2
  simp only [checkLoss,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at test
  rw [keep t (by omega),E] at active ⊢
  rw [← Nat.mul_sub]
  exact (test t ht).resolve_left (fun e => Nat.not_lt_of_ge (Nat.mul_le_mul_left _ e) active)

theorem lossSpec (ha : a=1 ∨ a=2) (hk : 3≤k) (v : Valid a k f)
    (keep : Preserves a k f) (ht : t<8^k) (active : E a k<f t) :
    2≤t ∧ Pays t (Y k) (f t-E a k+Z k) := by
  have main : Pays t (Y k) (f t-E a k+Z k) := by
    by_cases small : k≤7
    · by_cases short : t<128
      · exact numericLoss ha hk small keep short active
      exact bigLoss hk v ht (by omega) (by omega)
    have bound : 8*k+64<t := by
      by_cases low : t≤8*k+64
      · have e : loss a k=T*(16*k+128) := by unfold loss;split <;> omega
        have s := Nat.mul_le_mul_left (T*D^k) (by omega : 2*t≤16*k+128)
        rw [E,e,Nat.mul_left_comm (D^k)] at active
        rw [← Nat.mul_assoc] at active
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (v.linear ht) s) active)
      omega
    exact bigLoss hk v ht (by omega) (by omega)
  refine ⟨?_,main⟩
  have h := reserveEq hk
  by_cases low : t<2
  · have g := main.length (by omega : t≤2)
    change (f t-E a k+Z k)*484≤Y k*625 at g
    omega
  omega

end Classification.Octal.Cost
