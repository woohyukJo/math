import Classification.General.RadixRunOrder

/-! Charge the full length of equal spacings to the exponential growth of the change in deficit. A strict increase resets the lower exponent to the preceding spacing. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

namespace Run
variable {P : Nat → Prop}

def amount (R : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => amount R k+(R-(k+1))

theorem amount_mono (R : Nat) (le : i≤j) : amount R i≤amount R j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [← Nat.add_assoc,amount];omega

theorem total (le : k≤R) :
    2*amount R k+k*(k+1)=2*(k*R) := by
  induction k with
  | zero => simp [amount]
  | succ k ih =>
    have := ih (by omega)
    rw [amount,Nat.succ_mul k (k+1+1),Nat.mul_succ k (k+1),Nat.succ_mul k R]
    omega

def limit (R : Nat) := R/2-1
def reserve (R d e : Nat) :=
  R+if d≤R/2 then R-e+(amount R (limit R)-amount R (d-1)) else 0

theorem variation_bound (hb : D≤2^R) (p : 2^d*x=D+y) (high : y<D)
    (change : y≤x+2*d) (lo : 2^e≤x-y+(y-x)) (cap : d≤R/2) :
    e+d≤R := by
  have strict : 2^d*(x-y+(y-x))<2^(R+1) := by
    by_cases down : y≤x
    · have le := Nat.mul_le_mul_left (2^d) (by omega : x-y+(y-x)≤x)
      rw [Nat.pow_succ];omega
    have enough := pow_grows (by decide : 2≤2) d
    have le := Nat.mul_lt_mul_of_pos_left (by omega : x-y+(y-x)<2^d*2)
      (Nat.pow_pos (n:=d) (by decide : 0<2))
    rw [← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_succ,Nat.succ_eq_add_one] at le
    exact Nat.lt_of_lt_of_le le (Nat.pow_le_pow_right (by decide) (by omega))
  have low := Nat.mul_le_mul_left (2^d) lo
  rw [← Nat.pow_add] at low
  apply Nat.le_of_not_gt;intro gt
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : R+1≤d+e);omega

def Credit (c : Orbit b) (i d e : Nat) := 2^e≤variation b (c.atIndex i) (c.atIndex (i+d))

namespace Context
variable (a : Context c G S E R)
include a

theorem first_credit (step : Step c S E i d) : Credit c i d 1 := by
  have := (a.move step).2.2
  have := step.gap.left
  have := step.gap.right
  unfold Credit variation defect at *
  rw [Nat.pow_one];omega

theorem budget (step : Step c S E i d) (pay : Credit c i d e) (small : d≤R/2) :
    e+d≤R := by
  obtain ⟨p,m,_⟩ := a.move step
  have := c.bounds (i+d)
  have := a.base
  exact variation_bound a.radix p (by unfold defect;omega) m pay small

theorem next_credit (first : Step c S E i d) (next : Step c S E (i+d) s)
    (pay : Credit c i d e) :
    ∃ j, Credit c (i+d) s j ∧ d+reserve R s j≤reserve R d e := by
  obtain ⟨order,small⟩ := a.ordered first next
  have le := a.budget first pay small
  by_cases same : d=s
  · subst s
    refine ⟨d+e,?_,?_⟩
    · have grow := Arc.expansion
        (show Arc c (c.atIndex i) (c.atIndex (i+d)) d from ⟨i,first.gap,rfl,rfl⟩)
        (show Arc c (c.atIndex (i+d)) (c.atIndex (i+d+d)) d from ⟨i+d,next.gap,rfl,rfl⟩)
      unfold Credit at *
      rw [Nat.pow_add,← grow]
      exact Nat.mul_le_mul_left _ pay
    rw [reserve,reserve,if_pos small,if_pos small];omega
  refine ⟨d,?_,?_⟩
  · have eq := (a.move first).1
    obtain ⟨eq',_,ne⟩ := a.move next
    have one : 2^d∣(b-1)+defect b (c.atIndex (i+d)) := by rw [← eq];exact Nat.dvd_mul_right _ _
    have two : 2^d∣(b-1)+defect b (c.atIndex (i+d+s)) := by
      rw [← eq'];exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ order) _
    have dv := Nat.dvd_add (Nat.dvd_sub one two) (Nat.dvd_sub two one)
    simp only [Nat.add_sub_add_left] at dv
    unfold Credit variation
    apply Nat.le_of_dvd _ dv
    omega
  have firstPay : amount R d=amount R (d-1)+(R-d) := by
    have := first.long
    simpa only [Nat.sub_add_cancel (by omega : 1≤d)] using
      (show amount R (d-1+1)=amount R (d-1)+(R-(d-1+1)) by rw [amount])
  have more := amount_mono R (by omega : d≤s-1)
  unfold reserve
  rw [if_pos small]
  split <;> rename_i h
  · have := amount_mono R (by unfold limit;omega : s-1≤limit R)
    omega
  omega
end Context
end Run

end Classification.General.Radix
