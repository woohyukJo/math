import Classification.OctalCostExtend
namespace Classification.Octal.Cost
variable {k a : Nat} {f : Nat → Nat}

theorem totalFormula (a k : Nat) (f : Nat → Nat) :
    total a k f 8=D*f (8^k-1)+(S-D)*(f (8^k-1)-E a k) := by
  have e : S-D=R 1+R 2+R 3+R 4+R 5+R 6+R 7 := by decide +kernel
  rw [e]
  simp only [total,trim,if_true,Nat.succ_ne_zero,if_false, Nat.add_mul,Nat.sub_zero,
    Nat.zero_add, Nat.add_assoc,show R 0=D by decide]

theorem totalLower (a k : Nat) (f : Nat → Nat) :
    S*f (8^k-1)≤total a k f 8+(S-D)*E a k := by
  rw [totalFormula,Nat.add_assoc,← Nat.mul_add]
  have e : D+(S-D)=S := by decide +kernel
  have g := Nat.mul_le_mul_left (S-D)
    (by omega : f (8^k-1)≤f (8^k-1)-E a k+E a k)
  have b := Nat.add_le_add_left g (D*f (8^k-1))
  rw [← Nat.add_mul,e] at b
  exact b

theorem family (ha : a=1 ∨ a=2) (hk : 3≤k) :
    ∃ f, Valid a k f ∧ Preserves a k f ∧ mass a (k-3)≤f (8^k-1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : k=2
    · subst k
      refine ⟨_,seedValid ha,fun _ _ => rfl,?_⟩
      change D^3*seedEnd a≤D^3*seed a 511
      rw [seedLast ha];exact Nat.le_refl _
    obtain ⟨f,v,g,b⟩ := ih (by omega)
    have step : 3≤k := by omega
    refine ⟨_,extended ha step v g,keepSeed step g,?_⟩
    rw [show k+1-3=k-3+1 by omega,mass,Nat.sub_add_cancel step,
      show 8^k.succ=8*8^k from Nat.pow_succ',copyEnd _ _ _ _ (by decide : 0<8)]
    have r := Nat.le_trans (Nat.mul_le_mul_left S b) (totalLower a k f)
    unfold E at r
    omega

def target (a : Nat) := if a=1 then 11387 else 12940

def margin (k : Nat) := T*(16*k+135)

theorem firstMass (ha : a=1 ∨ a=2) :
    target a*D*S^7+D^8*margin 8≤mass a 5 := by
  rcases ha with rfl|rfl <;> decide +kernel

theorem marginStep (hk : 8≤k) (a : Nat) :
    D*margin (k+1)+(S-D)*loss a k≤S*margin k := by
  have e : loss a k=T*(16*k+128) := by unfold loss;split <;> omega
  rw [e]
  change 6103515625*(10000*(16*(k+1)+135))+26467156738*(10000*(16*k+128))≤
    32570672363*(10000*(16*k+135))
  omega

theorem massLower (ha : a=1 ∨ a=2) (hk : 8≤k) :
    target a*D*S^(k-1)+D^k*margin k≤mass a (k-3) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : k=7
    · subst k;exact firstMass ha
    have step : 8≤k := by omega
    have h := Nat.mul_le_mul_left S (ih step)
    rw [Nat.mul_add,Nat.mul_left_comm S (target a*D),← Nat.pow_succ',
      show (k-1).succ=k by omega] at h
    have b := Nat.mul_le_mul_left (D^k) (marginStep step a)
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.pow_succ,Nat.mul_left_comm _ (S-D),
      Nat.mul_left_comm (D^k) S] at b
    rw [show k+1-3=k-3+1 by omega,mass,Nat.sub_add_cancel (show 3≤k by omega),
      show k+1-1=k by omega]
    rw [show D^(k+1)=D^k.succ from rfl]
    omega

theorem potential (ha : a=1 ∨ a=2) (hk : 8≤k) :
    ∃ f, Valid a k f ∧ target a*D*S^(k-1)≤f (8^k-1) := by
  obtain ⟨f,g,_,h⟩ := family ha (by omega : 3≤k)
  exact ⟨f,g,by have := massLower ha hk;omega⟩

end Classification.Octal.Cost
